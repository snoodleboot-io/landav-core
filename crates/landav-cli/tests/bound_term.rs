//! `LAN-149`: **a bound is published as a term a consumer can evaluate.**
//!
//! The soundness oracle (`tools/soundness/oracle.py`) runs every complete
//! bound at the inputs it executed the function on. Until this field it could
//! only `eval` the rendered `bound` string, which is a parser for a format
//! nobody promised to keep. `bound_term` is the versioned wire DAG
//! `landav-bound` already pins, so these tests hold the process boundary to
//! three things: it is present beside every bound, it evaluates to what
//! `bound` says, and its variables are named as `bound` names them.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use std::collections::BTreeMap;
use std::io;

use common::Project;
use landav_bound::{Bound, BoundWire, Nat, TotalValuation, VarId};
use serde_json::Value;

const SOURCE: &str = r"
def rectangle(n: int, m: int) -> int:
    total = 0
    for i in range(n):
        for j in range(m):
            total += 1
    return total


def walk(items: list[int]) -> int:
    s = 0
    for i in range(len(items)):
        s += i
    return s


def holed(n: int) -> int:
    while n > 0:
        n -= 1
    return n
";

fn functions(stdout: &str) -> BTreeMap<String, Value> {
    let run: Value = serde_json::from_str(stdout).expect("--json must print one JSON document");
    run["functions"]
        .as_array()
        .expect("functions is an array")
        .iter()
        .map(|f| (f["name"].as_str().unwrap().to_owned(), f.clone()))
        .collect()
}

fn term_of(function: &Value) -> Bound {
    let wire: BoundWire =
        serde_json::from_value(function["bound_term"].clone()).expect("bound_term is a BoundWire");
    Bound::try_from_wire(&wire).expect("bound_term rebuilds")
}

#[test]
fn the_term_is_the_bound() -> io::Result<()> {
    let project = Project::new()?;
    let file = project.write("subject.py", SOURCE)?;
    let run = project.check(&file, &["--json"])?;
    let functions = functions(&run.stdout);

    for (name, function) in &functions {
        let term = term_of(function);
        // The rebuilt term renders exactly as the published `bound` does: the
        // two fields cannot describe different costs.
        assert_eq!(
            Some(term.to_string().as_str()),
            function["bound"].as_str(),
            "{name}"
        );
    }
    Ok(())
}

#[test]
fn variables_are_named_as_the_bound_names_them() -> io::Result<()> {
    let project = Project::new()?;
    let file = project.write("subject.py", SOURCE)?;
    let run = project.check(&file, &["--json"])?;
    let functions = functions(&run.stdout);

    let names = |name: &str| -> Vec<String> {
        term_of(&functions[name])
            .vars()
            .iter()
            .map(|v| v.symbol().to_string())
            .collect()
    };
    assert_eq!(names("rectangle"), ["m", "n"]);
    assert_eq!(names("walk"), ["len(items)"]);
    // A hole is a variable too, and a consumer must see it to refuse it.
    assert!(names("holed").iter().any(|v| v.starts_with('#')));
    Ok(())
}

#[test]
fn the_term_evaluates_to_the_cost() -> io::Result<()> {
    let project = Project::new()?;
    let file = project.write("subject.py", SOURCE)?;
    let run = project.check(&file, &["--json"])?;
    let functions = functions(&run.stdout);

    let at = |pairs: &[(&str, u64)]| {
        TotalValuation::saturating(
            pairs
                .iter()
                .map(|(name, value)| (VarId::new(*name), Nat::Fin(*value)))
                .collect(),
        )
    };
    // `total = 0`, `n` outer iterations each running `m` inner iterations of
    // two steps and one outer step, `return`: `2 + n (1 + 2m)`.
    assert_eq!(
        term_of(&functions["rectangle"]).eval(&at(&[("n", 3), ("m", 4)])),
        Nat::Fin(2 + 3 * (1 + 2 * 4))
    );
    Ok(())
}

#[test]
fn no_bound_no_term() -> io::Result<()> {
    let project = Project::new()?;
    let file = project.write(
        "subject.py",
        "def opaque(x):\n    async def g():\n        pass\n",
    )?;
    let run = project.check(&file, &["--json"])?;
    for function in functions(&run.stdout).values() {
        assert_eq!(
            function["bound"].is_null(),
            function.get("bound_term").is_none(),
            "{function}"
        );
    }
    Ok(())
}
