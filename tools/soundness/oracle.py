#!/usr/bin/env python3
"""Run every complete bound a `landav check --json` run reports, and fail on
any input that exceeds it.

# Why this exists

`LAN-149`, the soundness slice of F-040. A bound the code can exceed is the
one class of bug that invalidates the product, and until this existed nothing
checked a reported bound against the program actually running. The KoAT2
differential compares two analyses; this compares an analysis with the truth.

# The unit, and why the oracle can count it

`landav-its/src/lowering.rs` defines the engine's unit: **one step per source
statement executed, plus one per loop iteration**. The exiting loop test is
free. Python can count exactly that. The oracle rewrites every function body
so that a shared meter ticks:

* before each assignment (`=`, `+=`, `x: T = v`), `return` and `raise`;
* before each `if` (its test runs once, whichever arm is taken; an `elif` is
  an `if` in the `else` arm, and ticks only when it is reached);
* before each `with` (the line runs once, however many managers it opens);
* at the top of each `for` and `while` body (one per iteration that runs).

And never for `pass`, a bare expression, `try`, `except`, `break`,
`continue`, or a declaration.

# Why it may count low, and never high

That list is the subset of the engine's charges the oracle is *sure* of. A
bare `f(n)` line, a builtin priced by a signature row (`sum(items)` costs
`len(items)` to the engine and one tick here), a comprehension: the engine
charges these and the oracle counts less, or nothing. So the oracle
**under-measures**. That makes it miss some unsound bounds, and it can never
raise a false alarm. Every `exceeded` it reports is a real execution that ran
more steps than the bound allows.

A composed same-module callee *is* counted inside its caller, because the
meter is shared. That is how the engine charges it too.

# What it runs, and on what

Every function whose `bound_kind` is `exact` or `upper`, at module level,
undecorated, not a generator or coroutine. Inputs come from the parameter
annotations:

| annotation | values | bound variable |
| -- | -- | -- |
| `int` | `0..S` | the parameter's name |
| `bool` | `False`, `True` | none |
| `str` | strings of length `0..S` | `len(p)` |
| `list[int]`, `Sequence[int]`, `tuple[int, ...]`, ... | lists of length `0..S`, four contents each | `len(p)` |

`S` is chosen per function so the whole grid fits `--max-cases`, and is never
more than `--max-size`: a quadratic bound at size 2,000 is four million steps
for one execution, and the small sizes are where an off-by-one shows anyway.

One execution stops at `--max-steps`. If the bound at those inputs is larger
than that, the run is cut short without a verdict and counted as `truncated`;
it is never counted as having held.

Negative integers are **not** generated. A bound's variables range over the
naturals, so a negative argument has no value to evaluate the bound at.

A function the oracle cannot drive is reported `not-run` with the reason. It
is never counted as `held`, and `--strict` makes any `not-run` a failure, so a
fixture corpus cannot silently stop being checked.

# `--exact-met`: the oracle's own check

Soundness alone cannot catch the oracle counting *low*: an instrumenter that
dropped a tick would only ever report more `held`. On a corpus with no builtin
priced by a row - the fixture corpus is written that way - an `exact` bound
must be met at **every** input, so `--exact-met` makes an exact bound the run
fell short of a failure too. That is the planted under-count's detector, and
it also catches the engine calling a loose bound exact.

# It executes the code it checks

Each source file is imported and its functions are called, in a child process
per file with a wall-clock limit. Point it only at code you would run anyway.
The CI gate runs it on `tools/soundness/corpus`, which is written for it.

# Usage

    landav check --json tools/soundness/corpus > run.json
    python3 tools/soundness/oracle.py run.json --strict

Exit status: 0 when nothing exceeded (and, with `--strict`, nothing was left
not-run; with `--exact-met`, every exact bound was met), 1 otherwise, 2 for a
usage error.
"""

from __future__ import annotations

import argparse
import ast
import itertools
import json
import os
import random
import subprocess
import sys
from typing import Any

#: The largest value a `Nat` holds before it saturates to omega.
U64_MAX = (1 << 64) - 1

#: `Nat::MAX_FINITE_EXPONENT` mirrored loosely: any base >= 2 to this power
#: already overflows u64, so the exact threshold cannot change a result.
MAX_EXPONENT = 64

#: The kinds of bound that claim to be complete, and so can be checked.
COMPLETE = ("exact", "upper")

#: How many failing inputs one function's report keeps.
KEPT_EXAMPLES = 3

#: The meter's name in the subject's namespace. Dunder on both sides on
#: purpose: a name with two leading underscores and no trailing pair is
#: mangled inside a class body, and every method's tick would miss it.
METER = "__landav_meter__"


# -- bound evaluation ---------------------------------------------------------


class UnmappedVariable(Exception):
    """The bound mentions a variable no input provides."""


def evaluate(term: dict[str, Any], env: dict[str, int]) -> int | None:
    """`Bound::eval` over the `bound_term` wire DAG; `None` is omega.

    Mirrors `landav-bound`'s `Nat`: `+`, `*` and `max` saturate to omega past
    u64, omega absorbs in a product even against zero (`fold_product` checks
    omega first), `pow` is `base ^ arg`, and `log` is
    `ceil(log_base(max(1, arg)))` in integers.
    """
    if term.get("v") != 1:
        raise ValueError(f"unknown bound_term version {term.get('v')!r}")
    values: list[int | None] = []
    for node in term["nodes"]:
        op = node["op"]
        if op == "const":
            value = node["fin"]
        elif op == "var":
            if node["name"] not in env:
                raise UnmappedVariable(node["name"])
            value = env[node["name"]]
        elif op in ("sum", "max", "prod"):
            args = [values[i] for i in node["args"]]
            if any(a is None for a in args):
                value = None
            elif op == "sum":
                value = sum(args)  # type: ignore[arg-type]
            elif op == "max":
                value = max(args)  # type: ignore[type-var]
            elif 0 in args:
                value = 0
            else:
                value = 1
                for a in args:
                    value *= a  # type: ignore[operator]
        elif op == "trans":
            arg = values[node["arg"]]
            base = node["base"]
            if arg is None:
                value = None
            elif node["kind"] == "pow":
                value = None if arg >= MAX_EXPONENT else base**arg
            elif node["kind"] == "log":
                value = ceil_log(arg, base)
            else:
                raise ValueError(f"unknown trans kind {node['kind']!r}")
        else:
            raise ValueError(f"unknown bound_term op {op!r}")
        if value is not None and value > U64_MAX:
            value = None
        values.append(value)
    return values[term["root"]]


def ceil_log(value: int, base: int) -> int:
    """`ceil(log_base(max(1, value)))`, by integer multiplication only."""
    target, reached, exponent = max(1, value), 1, 0
    while reached < target:
        reached *= base
        exponent += 1
    return exponent


def variables(term: dict[str, Any]) -> list[str]:
    return sorted({n["name"] for n in term["nodes"] if n["op"] == "var"})


# -- instrumentation ----------------------------------------------------------


def _tick() -> ast.stmt:
    return ast.Expr(
        ast.Call(
            ast.Attribute(ast.Name(METER, ast.Load()), "tick", ast.Load()),
            [],
            [],
        )
    )


TICKED_BEFORE = (ast.Assign, ast.AugAssign, ast.Return, ast.Raise, ast.If, ast.With)
LOOPS = (ast.For, ast.While)


def instrument_block(stmts: list[ast.stmt]) -> list[ast.stmt]:
    """One block, each statement list exactly once.

    Recursion is by statement into its own blocks, never through a generic
    visitor as well: the spike did both and counted every nested block twice.
    """
    out: list[ast.stmt] = []
    for stmt in stmts:
        instrument_children(stmt)
        if isinstance(stmt, TICKED_BEFORE) or (
            isinstance(stmt, ast.AnnAssign) and stmt.value is not None
        ):
            out.append(_tick())
        elif isinstance(stmt, LOOPS):
            stmt.body.insert(0, _tick())
        out.append(stmt)
    return out


def instrument_children(stmt: ast.stmt) -> None:
    """Instruments the blocks `stmt` holds; a loop's own tick is the caller's."""
    if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
        stmt.body = instrument_block(stmt.body)
        return
    if isinstance(stmt, ast.ClassDef):
        # A class body is not a function body: its statements run once, at
        # import, and are not part of any call being measured.
        for inner in stmt.body:
            if isinstance(inner, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                instrument_children(inner)
        return
    for field in ("body", "orelse", "finalbody"):
        block = getattr(stmt, field, None)
        if isinstance(block, list) and block and isinstance(block[0], ast.stmt):
            setattr(stmt, field, instrument_block(block))
    for handler in getattr(stmt, "handlers", []):
        handler.body = instrument_block(handler.body)
    for case in getattr(stmt, "cases", []):
        case.body = instrument_block(case.body)


def instrument_module(tree: ast.Module) -> ast.Module:
    """Every function and method body; module-level statements are left alone."""
    for stmt in tree.body:
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            instrument_children(stmt)
    return ast.fix_missing_locations(tree)


class OverBudget(Exception):
    """The run passed the bound; raised from inside the measured function."""


class Meter:
    """The shared step counter, with a ceiling so an unsound bound on a loop
    that does not terminate is reported rather than hung on.

    The ceiling is the bound when the bound is affordable, and `--max-steps`
    when it is not; [`Meter.over`] says which one was passed.
    """

    def __init__(self) -> None:
        self.steps = 0
        self.limit = 0

    def reset(self, limit: int) -> None:
        self.steps = 0
        self.limit = limit

    def tick(self) -> None:
        self.steps += 1
        if self.steps > self.limit:
            raise OverBudget


# -- inputs -------------------------------------------------------------------

SEQUENCES = {
    "list", "List", "Sequence", "MutableSequence", "tuple", "Tuple",
    "Collection", "Sized",
}


class Domain:
    """How to make values for one parameter, and what the bound calls them."""

    def __init__(self, name: str, kind: str, element: str | None = None) -> None:
        self.name, self.kind, self.element = name, kind, element

    @property
    def variable(self) -> str | None:
        if self.kind == "int":
            return self.name
        if self.kind in ("str", "seq"):
            return f"len({self.name})"
        return None

    @property
    def sized(self) -> bool:
        return self.kind in ("int", "str", "seq")

    def value(self, size: int, variant: int, rng: random.Random) -> Any:
        if self.kind == "int":
            return size
        if self.kind == "bool":
            return bool(size)
        if self.kind == "str":
            return "".join("ab"[(i + variant) % 2] for i in range(size))
        elements = contents(size, variant, rng)
        if self.element == "str":
            elements = [str(e) for e in elements]
        return tuple(elements) if self.element_is_tuple else elements

    @property
    def element_is_tuple(self) -> bool:
        return self.kind == "seq" and self.element == "tuple-int"


def contents(size: int, variant: int, rng: random.Random) -> list[int]:
    """Four shapes of list, because a bound must hold for every content."""
    if variant == 0:
        return list(range(size))
    if variant == 1:
        return [0] * size
    if variant == 2:
        return list(range(size, 0, -1))
    return [rng.randrange(-size - 1, size + 2) for _ in range(size)]


VARIANTS = 4


def domain_of(arg: ast.arg) -> Domain | str:
    """The domain an annotation implies, or why there is none."""
    if arg.annotation is None:
        return f"parameter {arg.arg!r} has no annotation"
    text = ast.unparse(arg.annotation)
    node = arg.annotation
    if text in ("int", "bool", "str"):
        return Domain(arg.arg, text)
    if isinstance(node, ast.Subscript):
        outer = ast.unparse(node.value).rsplit(".", 1)[-1]
        inner = node.slice
        if outer in SEQUENCES:
            if outer in ("tuple", "Tuple"):
                if (
                    isinstance(inner, ast.Tuple)
                    and len(inner.elts) == 2
                    and isinstance(inner.elts[1], ast.Constant)
                    and inner.elts[1].value is Ellipsis
                    and ast.unparse(inner.elts[0]) == "int"
                ):
                    return Domain(arg.arg, "seq", "tuple-int")
            elif ast.unparse(inner) in ("int", "str"):
                return Domain(arg.arg, "seq", ast.unparse(inner))
    return f"parameter {arg.arg!r}: no inputs for annotation {text!r}"


def cases(domains: list[Domain], budget: int, largest: int):
    """Every combination of sizes `0..S`, with `S` as large as `budget` allows.

    Every list parameter shares one content variant per case, so contents add
    a factor of four rather than four to the power of the list count.
    """
    sized = [d for d in domains if d.sized]
    flags = [d for d in domains if d.kind == "bool"]
    lists = any(d.kind == "seq" for d in domains)
    factor = (VARIANTS if lists else 1) * (2 ** len(flags))
    top = 1
    while sized and top < largest and (top + 2) ** len(sized) * factor <= budget:
        top += 1
    sizes = {d.name: range(top + 1) for d in sized}
    sizes.update({d.name: range(2) for d in flags})
    names = [d.name for d in domains]
    for combo in itertools.product(*(sizes[n] for n in names)):
        for variant in range(VARIANTS if lists else 1):
            yield dict(zip(names, combo)), variant


# -- the worker: one source file, in its own process --------------------------


def defining_node(tree: ast.Module, name: str, line: int):
    for stmt in tree.body:
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)) and stmt.name == name:
            if stmt.lineno == line or any(d.lineno == line for d in stmt.decorator_list):
                return stmt
    return None


def is_generator(node: ast.AST) -> bool:
    """Whether `node`'s own body yields; nested functions do not count."""
    stack = list(ast.iter_child_nodes(node))
    while stack:
        child = stack.pop()
        if isinstance(child, (ast.Yield, ast.YieldFrom, ast.Await)):
            return True
        if isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda, ast.ClassDef)):
            continue
        stack.extend(ast.iter_child_nodes(child))
    return False


def not_run(spec: dict[str, Any], reason: str) -> dict[str, Any]:
    return {**spec, "status": "not-run", "reason": reason}


def check_function(spec, tree, namespace, meter, limits) -> dict[str, Any]:
    budget, largest, ceiling = limits
    if spec.get("class"):
        return not_run(spec, "a method; the oracle drives module-level functions only")
    node = defining_node(tree, spec["name"], spec["line"])
    if node is None:
        return not_run(spec, "no module-level definition at the reported line")
    if isinstance(node, ast.AsyncFunctionDef) or is_generator(node):
        return not_run(spec, "a generator or coroutine; calling it runs nothing")
    if node.decorator_list:
        return not_run(spec, "decorated; the name may not be bound to this body")
    arguments = node.args
    if arguments.vararg or arguments.kwarg:
        return not_run(spec, "takes *args or **kwargs")
    positional = arguments.posonlyargs + arguments.args
    defaults = dict(zip([a.arg for a in positional][::-1], arguments.defaults[::-1]))
    defaults.update(
        {a.arg: d for a, d in zip(arguments.kwonlyargs, arguments.kw_defaults) if d is not None}
    )
    domains: list[Domain] = []
    for arg in positional + arguments.kwonlyargs:
        domain = domain_of(arg)
        if isinstance(domain, str):
            if arg.arg in defaults:
                continue  # left to its default
            return not_run(spec, domain)
        domains.append(domain)
    provided = {d.variable for d in domains if d.variable}
    missing = [v for v in variables(spec["bound_term"]) if v not in provided]
    if missing:
        return not_run(spec, f"the bound mentions {missing[0]!r}, which no parameter provides")

    function = namespace.get(spec["name"])
    if not callable(function):
        return not_run(spec, "the name is not bound to a function after import")

    rng = random.Random(149)
    ran = met = raised = truncated = 0
    exceeded: list[dict[str, Any]] = []
    for sizes, variant in cases(domains, budget, largest):
        args = {d.name: d.value(sizes[d.name], variant, rng) for d in domains}
        env = {d.variable: sizes[d.name] for d in domains if d.variable}
        bound = evaluate(spec["bound_term"], env)
        affordable = bound is not None and bound <= ceiling
        meter.reset(bound if affordable else ceiling)
        over = False
        try:
            function(**args)
        except OverBudget:
            over = True
        except RecursionError:
            raised += 1
        except Exception:  # noqa: BLE001 - the subject's own failure is a run
            raised += 1
        if over and not affordable:
            # Stopped at the ceiling, short of a bound too large to afford:
            # no verdict either way.
            truncated += 1
            continue
        ran += 1
        if over:
            exceeded.append({"inputs": env, "variant": variant, "measured_at_least": meter.steps, "bound": bound})
        elif bound is not None and meter.steps == bound:
            met += 1
    if not exceeded and ran == 0:
        return not_run(spec, f"every execution passed --max-steps ({truncated} truncated)")
    result = {
        **spec,
        "status": "exceeded" if exceeded else "held",
        "cases": ran,
        "truncated": truncated,
        "met": met,
        "raised": raised,
        "exceeded": len(exceeded),
        "examples": exceeded[:KEPT_EXAMPLES],
    }
    return result


def worker(path: str, limits: tuple[int, int, int]) -> None:
    """Reads the specs for one file on stdin, writes results on stdout."""
    specs = json.load(sys.stdin)
    with open(path, encoding="utf-8") as handle:
        source = handle.read()
    tree = ast.parse(source, path)
    instrumented = instrument_module(ast.parse(source, path))
    meter = Meter()
    namespace: dict[str, Any] = {"__name__": "landav_oracle_subject", "__file__": path, METER: meter}
    try:
        exec(compile(instrumented, path, "exec"), namespace)  # noqa: S102 - the point
    except BaseException as error:  # noqa: BLE001
        why = f"the module failed to import: {type(error).__name__}: {error}"
        json.dump([not_run(s, why) for s in specs], sys.stdout)
        return
    sys.setrecursionlimit(10_000)
    results = [check_function(s, tree, namespace, meter, limits) for s in specs]
    json.dump(results, sys.stdout)


# -- the driver ---------------------------------------------------------------


def specs_of(run: dict[str, Any]):
    """The complete bounds a run reports, by file."""
    by_file: dict[str, list[dict[str, Any]]] = {}
    for f in run["functions"]:
        if f.get("bound_kind") not in COMPLETE:
            continue
        spec = {
            "name": f["name"],
            "class": f.get("class"),
            "file": f["file"],
            "line": f["line"],
            "bound": f["bound"],
            "bound_kind": f["bound_kind"],
            "bound_term": f.get("bound_term"),
        }
        by_file.setdefault(f["file"], []).append(spec)
    return by_file


def drive(
    run: dict[str, Any], root: str | None, limits: tuple[int, int, int], timeout: float
) -> list[dict[str, Any]]:
    budget, largest, ceiling = limits
    results: list[dict[str, Any]] = []
    for file, specs in sorted(specs_of(run).items()):
        runnable = [s for s in specs if s["bound_term"] is not None]
        results += [not_run(s, "the run carries no bound_term for it") for s in specs if s["bound_term"] is None]
        if not runnable:
            continue
        path = file if root is None or os.path.isabs(file) else os.path.join(root, file)
        try:
            child = subprocess.run(
                [sys.executable, "-I", os.path.abspath(__file__), "--worker", path,
                 "--max-cases", str(budget), "--max-size", str(largest), "--max-steps", str(ceiling)],
                input=json.dumps(runnable),
                capture_output=True,
                text=True,
                timeout=timeout,
                check=False,
            )
        except subprocess.TimeoutExpired:
            results += [not_run(s, f"the file did not finish within {timeout:g}s") for s in runnable]
            continue
        try:
            results += json.loads(child.stdout)
        except json.JSONDecodeError:
            tail = child.stderr.strip().splitlines()[-1:] or ["no output"]
            results += [not_run(s, f"the worker failed: {tail[0]}") for s in runnable]
    return results


def short_of_exact(result: dict[str, Any]) -> bool:
    """An exact bound some execution came in under."""
    return (
        result["status"] == "held"
        and result["bound_kind"] == "exact"
        and result["met"] < result["cases"]
    )


def summarise(results: list[dict[str, Any]], out) -> dict[str, int]:
    counts = {"held": 0, "exceeded": 0, "not-run": 0, "short-of-exact": 0}
    for r in results:
        counts[r["status"]] += 1
        counts["short-of-exact"] += short_of_exact(r)
    for r in results:
        if r["status"] == "exceeded":
            first = r["examples"][0]
            print(
                f"EXCEEDED {r['file']}:{r['line']} {r['name']}  {r['bound_kind']} {r['bound']}"
                f"  at {first['inputs']} ran past {first['bound']}",
                file=out,
            )
    for r in results:
        if short_of_exact(r):
            print(
                f"short    {r['file']}:{r['line']} {r['name']}  exact {r['bound']}"
                f"  met at {r['met']} of {r['cases']} inputs",
                file=out,
            )
    for r in results:
        if r["status"] == "not-run":
            print(f"not-run  {r['file']}:{r['line']} {r['name']}  {r['reason']}", file=out)
    cases = sum(r.get("cases", 0) for r in results)
    print(
        f"{counts['held']} held, {counts['exceeded']} exceeded, {counts['not-run']} not run,"
        f" {counts['short-of-exact']} exact bounds not met everywhere ({cases} executions)",
        file=out,
    )
    return counts


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("run", nargs="?", help="a `landav check --json` report; `-` for stdin")
    parser.add_argument("--root", help="resolve the run's relative file paths against this")
    parser.add_argument("--max-cases", type=int, default=2000, help="executions per function")
    parser.add_argument("--max-size", type=int, default=16, help="largest size generated")
    parser.add_argument("--max-steps", type=int, default=1_000_000, help="steps per execution")
    parser.add_argument("--timeout", type=float, default=120.0, help="seconds per source file")
    parser.add_argument("--strict", action="store_true", help="a function not run is a failure")
    parser.add_argument(
        "--exact-met", action="store_true", help="an exact bound not met at every input is a failure"
    )
    parser.add_argument("--report", help="write every result as JSON here")
    parser.add_argument("--worker", help=argparse.SUPPRESS)
    args = parser.parse_args(argv)
    limits = (args.max_cases, args.max_size, args.max_steps)
    if args.worker:
        worker(args.worker, limits)
        return 0
    if args.run is None:
        parser.error("a run is required")
    if args.run == "-":
        run = json.load(sys.stdin)
    else:
        with open(args.run, encoding="utf-8") as handle:
            run = json.load(handle)
    results = drive(run, args.root, limits, args.timeout)
    if args.report:
        with open(args.report, "w", encoding="utf-8") as handle:
            json.dump(results, handle, indent=2)
    counts = summarise(results, sys.stdout)
    if (
        counts["exceeded"]
        or (args.strict and counts["not-run"])
        or (args.exact_met and counts["short-of-exact"])
    ):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
