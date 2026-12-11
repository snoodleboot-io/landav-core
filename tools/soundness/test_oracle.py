#!/usr/bin/env python3
"""The soundness oracle's own tests (`LAN-149`).

An oracle nobody tested is a second thing to trust. The spike's first version
counted every nested block twice and would have passed any bound too high to
matter; these tests are why that cannot come back unnoticed.

    python3 -I tools/soundness/test_oracle.py

Needs no `landav` binary: every run here is written by hand, with the bound a
real run would carry, so a failure names the oracle and nothing else.
"""

from __future__ import annotations

import ast
import importlib.util
import io
import json
import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("oracle", os.path.join(HERE, "oracle.py"))
assert _spec is not None and _spec.loader is not None
oracle = importlib.util.module_from_spec(_spec)
sys.modules["oracle"] = oracle
_spec.loader.exec_module(oracle)


# -- terms, spelled the way `bound_term` spells them ---------------------------


class Term:
    """Builds a wire DAG: each call appends a node and returns its index."""

    def __init__(self) -> None:
        self.nodes: list[dict] = []

    def add(self, node: dict) -> int:
        self.nodes.append(node)
        return len(self.nodes) - 1

    def const(self, value: int | None) -> int:
        return self.add({"op": "const", "fin": value})

    def var(self, name: str) -> int:
        return self.add({"op": "var", "name": name})

    def op(self, op: str, *args: int) -> int:
        return self.add({"op": op, "args": list(args)})

    def trans(self, kind: str, base: int, arg: int) -> int:
        return self.add({"op": "trans", "kind": kind, "base": base, "arg": arg})

    def at(self, root: int) -> dict:
        return {"v": 1, "nodes": self.nodes, "root": root}


def linear(a: int, b: int, var: str = "n") -> dict:
    """`a + b * var`."""
    t = Term()
    return t.at(t.op("sum", t.const(a), t.op("prod", t.const(b), t.var(var))))


def square(a: int, var: str = "n") -> dict:
    """`a + var * var`."""
    t = Term()
    v = t.var(var)
    return t.at(t.op("sum", t.const(a), t.op("prod", v, v)))


class Evaluation(unittest.TestCase):
    def test_arithmetic(self) -> None:
        self.assertEqual(oracle.evaluate(linear(2, 3), {"n": 5}), 17)
        self.assertEqual(oracle.evaluate(square(2), {"n": 4}), 18)

    def test_max(self) -> None:
        t = Term()
        term = t.at(t.op("max", t.var("n"), t.var("m")))
        self.assertEqual(oracle.evaluate(term, {"n": 3, "m": 9}), 9)

    def test_log_is_the_ceiling_and_never_below_zero(self) -> None:
        t = Term()
        term = t.at(t.trans("log", 2, t.var("n")))
        self.assertEqual(
            [oracle.evaluate(term, {"n": n}) for n in (0, 1, 2, 3, 4, 5, 8, 9)],
            [0, 0, 1, 2, 2, 3, 3, 4],
        )

    def test_pow(self) -> None:
        t = Term()
        term = t.at(t.trans("pow", 2, t.var("n")))
        self.assertEqual(oracle.evaluate(term, {"n": 10}), 1024)
        self.assertIsNone(oracle.evaluate(term, {"n": 64}), "2^64 is past u64: omega")

    def test_omega_absorbs_a_product_even_against_zero(self) -> None:
        t = Term()
        term = t.at(t.op("prod", t.const(None), t.var("n")))
        self.assertIsNone(oracle.evaluate(term, {"n": 0}))

    def test_zero_annihilates_a_finite_product(self) -> None:
        self.assertEqual(oracle.evaluate(square(0), {"n": 0}), 0)

    def test_an_unmapped_variable_is_refused_not_zero(self) -> None:
        with self.assertRaises(oracle.UnmappedVariable):
            oracle.evaluate(linear(1, 1, "len(items)"), {"n": 3})

    def test_an_unknown_version_is_refused(self) -> None:
        with self.assertRaises(ValueError):
            oracle.evaluate({"v": 2, "nodes": [], "root": 0}, {})


# -- instrumentation: the unit, construct by construct -------------------------


def steps(source: str, call: str) -> int:
    """How many steps the oracle counts for `call` after defining `source`."""
    tree = oracle.instrument_module(ast.parse(source))
    meter = oracle.Meter()
    namespace = {oracle.METER: meter}
    exec(compile(tree, "<test>", "exec"), namespace)
    meter.reset(10**9)
    eval(call, namespace)
    return meter.steps


class Unit(unittest.TestCase):
    def test_statements_and_return(self) -> None:
        self.assertEqual(steps("def f():\n a = 1\n a += 1\n b: int = a\n return b\n", "f()"), 4)

    def test_a_declaration_without_a_value_is_free(self) -> None:
        self.assertEqual(steps("def f():\n a: int\n return 0\n", "f()"), 1)

    def test_one_step_per_iteration_and_the_exit_is_free(self) -> None:
        self.assertEqual(steps("def f(n):\n for i in range(n):\n  x = i\n", "f(5)"), 10)
        self.assertEqual(steps("def f(n):\n while n:\n  n -= 1\n", "f(4)"), 8)

    def test_nested_blocks_are_counted_once(self) -> None:
        # The spike's bug: visiting each block through two paths doubled this.
        source = "def f(n):\n for i in range(n):\n  for j in range(n):\n   x = 1\n"
        self.assertEqual(steps(source, "f(3)"), 3 + 3 * 3 * 2)

    def test_an_if_costs_its_test_whichever_arm(self) -> None:
        source = "def f(c):\n if c:\n  a = 1\n else:\n  a = 2\n  a = 3\n"
        self.assertEqual(steps(source, "f(True)"), 2)
        self.assertEqual(steps(source, "f(False)"), 3)

    def test_an_elif_ticks_only_when_reached(self) -> None:
        source = "def f(k):\n if k == 0:\n  a = 0\n elif k == 1:\n  a = 1\n else:\n  a = 2\n"
        self.assertEqual(steps(source, "f(0)"), 2)
        self.assertEqual(steps(source, "f(1)"), 3)
        self.assertEqual(steps(source, "f(2)"), 3)

    def test_what_costs_nothing(self) -> None:
        source = (
            'def f(n):\n "doc"\n pass\n ...\n n + 1\n'
            " for i in range(n):\n  if i:\n   continue\n  break\n"
        )
        # One iteration and its `if` test, then `break`; nothing else ticks.
        self.assertEqual(steps(source, "f(5)"), 2)

    def test_try_is_free_and_its_blocks_are_not(self) -> None:
        source = (
            "def f(n):\n try:\n  a = 1\n  raise ValueError\n"
            " except ValueError:\n  a = 2\n finally:\n  a = 3\n"
        )
        self.assertEqual(steps(source, "f(0)"), 4)

    def test_with_is_one_step(self) -> None:
        source = (
            "import contextlib\n"
            "def f():\n with contextlib.nullcontext(), contextlib.nullcontext():\n  a = 1\n"
        )
        self.assertEqual(steps(source, "f()"), 2)

    def test_a_same_module_callee_is_counted_inside_its_caller(self) -> None:
        source = "def g(n):\n for i in range(n):\n  a = i\n\ndef f(n):\n return g(n)\n"
        self.assertEqual(steps(source, "f(3)"), 1 + 6)

    def test_methods_are_instrumented_and_class_bodies_are_not(self) -> None:
        # Also the name-mangling regression: inside a class, a meter named
        # `__x` would have been looked up as `_C__x`.
        source = "class C:\n x = 1\n def m(self):\n  return 1\n"
        self.assertEqual(steps(source, "C().m()"), 1)


# -- end to end: hand-written runs through the real driver ----------------------


SOURCE = '''
def triangle(n: int) -> int:
    total = 0
    for i in range(n):
        for j in range(i):
            total += j
    return total


def total(items: list[int]) -> int:
    s = 0
    for x in items:
        if x > 0:
            s += x
    return s


def forever(n: int) -> int:
    while True:
        n += 1


def untyped(n):
    return n


def defaulted(n: int, scale=3) -> int:
    for i in range(n):
        scale += 1
    return scale


class Box:
    def size(self, n: int) -> int:
        return n
'''


class EndToEnd(unittest.TestCase):
    def setUp(self) -> None:
        self.dir = tempfile.TemporaryDirectory()
        self.path = os.path.join(self.dir.name, "subject.py")
        with open(self.path, "w", encoding="utf-8") as handle:
            handle.write(SOURCE)
        self.lines = {
            node.name: node.lineno
            for node in ast.walk(ast.parse(SOURCE))
            if isinstance(node, ast.FunctionDef)
        }

    def tearDown(self) -> None:
        self.dir.cleanup()

    def run_with(self, *functions: tuple, flags: tuple = ()) -> tuple[int, list[dict], str]:
        run = {
            "functions": [
                {
                    "name": name,
                    "class": cls,
                    "file": "subject.py",
                    "line": self.lines[name.split(".")[-1]],
                    "bound": "(as term)",
                    "bound_kind": kind,
                    "bound_term": term,
                }
                for name, kind, term, cls in (f if len(f) == 4 else (*f, None) for f in functions)
            ]
        }
        run_path = os.path.join(self.dir.name, "run.json")
        report = os.path.join(self.dir.name, "report.json")
        with open(run_path, "w", encoding="utf-8") as handle:
            json.dump(run, handle)
        out = io.StringIO()
        stdout, sys.stdout = sys.stdout, out
        try:
            code = oracle.main(
                [run_path, "--root", self.dir.name, "--report", report, "--timeout", "60", *flags]
            )
        finally:
            sys.stdout = stdout
        with open(report, encoding="utf-8") as handle:
            return code, json.load(handle), out.getvalue()

    def test_the_true_bound_holds_and_is_met(self) -> None:
        code, [result], _ = self.run_with(("triangle", "exact", square(2)), flags=("--exact-met",))
        self.assertEqual((code, result["status"]), (0, "held"))
        self.assertEqual(result["met"], result["cases"])

    def test_a_planted_over_count_is_caught_with_its_inputs(self) -> None:
        # The engine claiming one step fewer than the program runs: the class
        # of bug the oracle exists for.
        code, [result], text = self.run_with(("triangle", "exact", square(1)))
        self.assertEqual((code, result["status"]), (1, "exceeded"))
        self.assertEqual(result["exceeded"], result["cases"])
        self.assertEqual(result["examples"][0]["inputs"], {"n": 0})
        self.assertIn("EXCEEDED", text)

    def test_a_bound_of_the_wrong_degree_is_caught_where_it_crosses(self) -> None:
        # `2 + 3n` holds up to n = 3 and fails from n = 4: the oracle must
        # look past the small sizes.
        code, [result], _ = self.run_with(("triangle", "upper", linear(2, 3)))
        self.assertEqual((code, result["status"]), (1, "exceeded"))
        self.assertEqual(result["examples"][0]["inputs"], {"n": 4})

    def test_a_planted_under_count_fails_exact_met(self) -> None:
        # The bound one too high: sound, so not exceeded, but an `exact`
        # claim the run never meets. Only `--exact-met` sees it, and that is
        # what catches an instrumenter that has started dropping ticks.
        code, [result], text = self.run_with(("triangle", "exact", square(3)))
        self.assertEqual((code, result["status"], result["met"]), (0, "held", 0))
        code, _, text = self.run_with(("triangle", "exact", square(3)), flags=("--exact-met",))
        self.assertEqual(code, 1)
        self.assertIn("short", text)

    def test_contents_matter_not_only_lengths(self) -> None:
        # The true cost is `2 + 2 len(items) + positives`, so `2 + 2 len`
        # holds for an all-zero list and fails for any list with a positive
        # element. Lengths alone cannot expose it; contents must vary.
        term = linear(2, 2, "len(items)")
        code, [result], _ = self.run_with(("total", "upper", term))
        self.assertEqual((code, result["status"]), (1, "exceeded"))
        self.assertNotEqual(result["examples"][0]["variant"], 1, "all zeros cannot expose it")

    def test_a_loop_that_never_ends_is_reported_not_hung_on(self) -> None:
        code, [result], _ = self.run_with(("forever", "upper", linear(5, 5)))
        self.assertEqual((code, result["status"]), (1, "exceeded"))

    def test_a_default_is_left_alone_and_the_rest_is_driven(self) -> None:
        code, [result], _ = self.run_with(("defaulted", "exact", linear(1, 2)), flags=("--exact-met",))
        self.assertEqual((code, result["status"]), (0, "held"))

    def test_what_cannot_be_driven_is_not_run_and_never_held(self) -> None:
        code, results, _ = self.run_with(
            ("untyped", "exact", linear(1, 0)),
            ("Box.size", "exact", linear(1, 0), "Box"),
            ("triangle", "exact", linear(1, 1, "len(other)")),
        )
        self.assertEqual(code, 0, "not-run alone is not a failure without --strict")
        reasons = [r.get("reason", "") for r in results]
        self.assertTrue(all(r["status"] == "not-run" for r in results), results)
        self.assertTrue(any("no annotation" in r for r in reasons), reasons)
        self.assertTrue(any("method" in r for r in reasons), reasons)
        self.assertTrue(any("'len(other)'" in r for r in reasons), reasons)

    def test_strict_makes_not_run_a_failure(self) -> None:
        code, _, _ = self.run_with(("untyped", "exact", linear(1, 0)), flags=("--strict",))
        self.assertEqual(code, 1)

    def test_partial_bounds_are_not_checked(self) -> None:
        code, results, _ = self.run_with(("triangle", "partial", square(0)))
        self.assertEqual((code, results), (0, []))


class Inputs(unittest.TestCase):
    def test_the_grid_respects_the_budget_and_the_size_cap(self) -> None:
        one = [oracle.Domain("n", "int")]
        self.assertEqual(len(list(oracle.cases(one, 2000, 16))), 17)
        two = [oracle.Domain("n", "int"), oracle.Domain("m", "int")]
        self.assertLessEqual(len(list(oracle.cases(two, 100, 16))), 100)

    def test_annotations(self) -> None:
        def domain(source: str):
            arg = ast.parse(f"def f({source}): pass").body[0].args.args[0]
            return oracle.domain_of(arg)

        self.assertEqual(domain("n: int").variable, "n")
        self.assertEqual(domain("xs: list[int]").variable, "len(xs)")
        self.assertEqual(domain("xs: typing.Sequence[int]").variable, "len(xs)")
        self.assertEqual(domain("xs: tuple[int, ...]").variable, "len(xs)")
        self.assertEqual(domain("s: str").variable, "len(s)")
        self.assertIsInstance(domain("xs: dict[int, int]"), str)
        self.assertIsInstance(domain("xs: tuple[int, int]"), str)


if __name__ == "__main__":
    unittest.main()
