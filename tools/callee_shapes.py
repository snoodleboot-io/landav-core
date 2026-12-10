#!/usr/bin/env python3
"""Count a run's `call` holes by the *shape* of the callee they refused on.

# Why this exists

`landav check --json` records a `call` hole's callee as a bare spelling -
`len`, `.append` - because that is what the lowering refused on. It does not
record the receiver, so the report cannot answer the question LAN-124 asked:
*how much of the `call` wall is* `self.m()`*, how much is* `module.m()`*, how
much is a bare function in the same module?* Those shapes need different
machinery, and their counts are what order the work.

The answer is recoverable: every hole carries an `origin` of
`file:line:column`, so re-parsing the source and looking at the `Call` node at
that position gives the receiver. That is what this script does. LAN-124's
original table was produced by hand this way and thrown away; it is committed
here because the ticket's acceptance clause asks for the same count again
after the composition work, and will ask again.

# What it counts

Two populations, matching LAN-124:

* `holes` - every `call` hole in a function whose holes are *all* `call`.
  Those are the functions where closing the `call` wall is sufficient; a
  function also holed by `attribute` is not waiting on this work. This is the
  same population the `blocked by one construct` row of `landav diff` counts,
  so the two reports agree by construction. Note `holes`, not `refused`: a
  refusal that cost a step without opening a hole is not part of the wall.
* `functions` - of those, the functions whose `call` holes are *all* of this
  one shape, so the row names what closing that shape alone would finish.

# Usage

    python3 tools/callee_shapes.py <run.json> [--corpus-root PATH]

# Two subtleties

*Column convention.* A hole's `origin` column is 1-based and
`ast.col_offset` is 0-based, so the key is `col_offset + 1`.

*Position is not a key.* In `f().m()` the inner `f()` and the outer `.m()`
both start at `f`, so a map keyed by position alone loses one of them - which
is why a first cut of this script reported zero `f().m()`. The callee's
spelling disambiguates them, and the run already records it: the `refused`
entry sharing the hole's origin carries `detail`, spelled the way this script
spells a callee (`f` for a name, `.m` for an attribute). So the key is
position *and* spelling.
"""

from __future__ import annotations

import argparse
import ast
import json
import sys
from collections import Counter, defaultdict
from pathlib import Path

# The shapes, in the order LAN-124 reported them.
SHAPES = [
    "bare f()",
    "self.m()",
    "module.m()",
    "module.attr.m()",
    "self.attr.m()",
    "param.m()",
    "f().m()",
    "other",
]


def spelling(func: ast.expr) -> str:
    """The callee as the run's `detail` spells it: `f`, or `.m` for a method."""
    if isinstance(func, ast.Name):
        return func.id
    if isinstance(func, ast.Attribute):
        return f".{func.attr}"
    return "?"


class ShapeMap(ast.NodeVisitor):
    """Classify every `Call` in one module by its callee's shape.

    The receiver's spelling alone is ambiguous: `x.m()` is `module.m()` when
    `x` is an imported module and `param.m()` when `x` is a parameter of the
    enclosing function. So the walk carries both contexts.
    """

    def __init__(self) -> None:
        self.modules: set[str] = set()
        self.params: list[set[str]] = []
        # (line, column) -> callee spelling -> shape. Two calls can start at
        # one position, so the spelling is part of the key.
        self.shapes: dict[tuple[int, int], dict[str, str]] = {}

    # -- context -----------------------------------------------------------
    def visit_Import(self, node: ast.Import) -> None:
        for alias in node.names:
            # `import a.b` binds `a`; `import a.b as c` binds `c`.
            self.modules.add(alias.asname or alias.name.split(".")[0])
        self.generic_visit(node)

    def _function(self, node) -> None:
        a = node.args
        names = {
            arg.arg
            for arg in [*a.posonlyargs, *a.args, *a.kwonlyargs]
            if arg.arg != "self"
        }
        if a.vararg:
            names.add(a.vararg.arg)
        if a.kwarg:
            names.add(a.kwarg.arg)
        self.params.append(names)
        self.generic_visit(node)
        self.params.pop()

    visit_FunctionDef = _function
    visit_AsyncFunctionDef = _function

    # -- the classification ------------------------------------------------
    def visit_Call(self, node: ast.Call) -> None:
        at = self.shapes.setdefault((node.lineno, node.col_offset + 1), {})
        at[spelling(node.func)] = self._shape(node.func)
        self.generic_visit(node)

    def _shape(self, func: ast.expr) -> str:
        if isinstance(func, ast.Name):
            return "bare f()"
        if not isinstance(func, ast.Attribute):
            # `f[i]()`, `(a or b)()`, a lambda applied in place.
            return "other"
        receiver = func.value
        if isinstance(receiver, ast.Name):
            if receiver.id == "self":
                return "self.m()"
            if receiver.id in self.modules:
                return "module.m()"
            if any(receiver.id in frame for frame in self.params):
                return "param.m()"
            return "other"  # a local, a global, `cls`
        if isinstance(receiver, ast.Attribute):
            base = receiver.value
            while isinstance(base, ast.Attribute):
                base = base.value
            if isinstance(base, ast.Name):
                if base.id == "self":
                    return "self.attr.m()"
                if base.id in self.modules:
                    # `os.path.join()`. Split from `module.m()` because a
                    # module-attribute row (LAN-128) is keyed by the module's
                    # real name and reaches the one-level shape; whether it
                    # reaches this one depends on the submodule being a module
                    # and not a class, which the source alone does not say.
                    return "module.attr.m()"
            return "other"  # `a.b.m()`, `module.Class.m()`
        if isinstance(receiver, ast.Call):
            return "f().m()"
        return "other"  # `'lit'.m()`, `a[i].m()`, `(...).m()`


def shape_map(path: Path) -> dict[tuple[int, int], dict[str, str]]:
    """Positions to shapes for one file, empty if it will not parse.

    A file this interpreter cannot parse is reported, not guessed at: the
    venv corpus is 3.14 source and may use syntax this interpreter predates.
    """
    try:
        tree = ast.parse(path.read_text(encoding="utf-8", errors="replace"))
    except (OSError, SyntaxError, ValueError) as why:
        print(f"unparsed {path}: {why}", file=sys.stderr)
        return {}
    mapper = ShapeMap()
    mapper.visit(tree)
    return mapper.shapes


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path, help="a `landav check --json` report")
    args = parser.parse_args()

    run = json.loads(args.run.read_text())

    # The population: functions whose holes are all `call`.
    blocked: list[dict] = []
    for function in run["functions"]:
        holes_of = function.get("holes") or []
        if holes_of and all(h["construct"] == "call" for h in holes_of):
            blocked.append(function)

    # Group the origins by file so each file is parsed once.
    by_file: dict[str, list[tuple[int, int]]] = defaultdict(list)
    for function in blocked:
        for hole in function["holes"]:
            path, line, column = hole["origin"].rsplit(":", 2)
            by_file[path].append((int(line), int(column)))

    maps = {path: shape_map(Path(path)) for path in by_file}

    holes = Counter()
    unmatched = 0
    ambiguous = 0
    functions = Counter()
    for function in blocked:
        # The callee spellings the run refused on, by origin. A hole names no
        # callee itself; the refusal at its origin does.
        spellings: dict[str, list[str]] = defaultdict(list)
        for refusal in function.get("refused") or []:
            if refusal["construct"] == "call":
                spellings[refusal["origin"]].append(refusal["detail"])

        own = Counter()
        for hole in function["holes"]:
            path, line, column = hole["origin"].rsplit(":", 2)
            at = maps[path].get((int(line), int(column)))
            if not at:
                # No `Call` at that position: a file that would not parse, or
                # a hole the lowering attributed to a position the parser puts
                # elsewhere. Counted, never silently folded into a shape.
                unmatched += 1
                continue
            named = [s for s in spellings.get(hole["origin"], []) if s in at]
            candidates = {at[s] for s in named} if named else set(at.values())
            if len(candidates) != 1:
                # Two calls start here and the refusal does not say which, or
                # says one this script cannot spell. Never guessed at.
                ambiguous += 1
                continue
            shape = candidates.pop()
            holes[shape] += 1
            own[shape] += 1
        if len(own) == 1:
            functions[next(iter(own))] += 1

    total_holes = sum(holes.values())
    print(f"{args.run.name}: {len(blocked):,} functions blocked by `call` alone")
    print(
        f"{total_holes:,} `call` holes classified, "
        f"{unmatched:,} at no call, {ambiguous:,} ambiguous\n"
    )
    print(f"{'shape':<16}{'holes':>9}{'functions blocked by this shape alone':>40}")
    for shape in SHAPES:
        if holes[shape] or functions[shape]:
            print(f"{shape:<16}{holes[shape]:>9,}{functions[shape]:>40,}")
    print(f"{'TOTAL':<16}{total_holes:>9,}{sum(functions.values()):>40,}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
