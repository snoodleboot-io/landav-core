//! `LAN-136`: **a stub's exact `0` is counted, and counted apart.**
//!
//! On a venv corpus 3,849 of 6,427 exact functions had bound `0` and no
//! statement in them: `@overload` stubs, protocols, `pass`. Each bound is
//! correct. The headline built from them was not, because "exact bounds on
//! 6,427 functions" reads as 6,427 costs proved. These tests hold the process
//! boundary to the fix: every function says what its body holds, the summary
//! counts the stubs and the coverage without them, and `landav report` prints
//! `exact` both ways.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use std::io;

use common::{EXIT_CLEAN, Project};
use serde_json::Value;

/// One of each shape, and one function with a body that lowers.
const SHAPES: &str = r#"from typing import overload

def documented() -> None:
    """Only a docstring."""

def placeholder() -> None:
    pass

@overload
def pick(x: int) -> int: ...

def pick(x):
    return x

def unfinished() -> None:
    raise NotImplementedError
"#;

fn run_of(stdout: &str) -> Value {
    serde_json::from_str(stdout).expect("--json must print one JSON document")
}

#[test]
fn every_function_says_what_its_body_holds() -> io::Result<()> {
    let project = Project::new()?;
    let file = project.write("shapes.py", SHAPES)?;
    let run = project.check(&file, &["--json"])?;
    let json = run_of(&run.stdout);

    let bodies: Vec<(&str, &str)> = json["functions"]
        .as_array()
        .expect("functions is an array")
        .iter()
        .map(|f| (f["name"].as_str().unwrap(), f["body"].as_str().unwrap()))
        .collect();
    assert_eq!(
        bodies,
        [
            ("documented", "docstring"),
            ("placeholder", "pass"),
            ("pick", "ellipsis"),
            ("pick", "statements"),
            // Does something when run, so it is not a stub, whatever it costs.
            ("unfinished", "statements"),
        ],
        "{}",
        run.describe()
    );
    Ok(())
}

#[test]
fn the_summary_counts_stubs_and_the_coverage_without_them() -> io::Result<()> {
    let project = Project::new()?;
    let file = project.write("shapes.py", SHAPES)?;
    let run = project.check(&file, &["--json"])?;
    let summary = &run_of(&run.stdout)["summary"];

    assert_eq!(summary["functions"], 5, "{}", run.describe());
    assert_eq!(summary["trivial_functions"], 3, "{}", run.describe());
    // The two with a body: `pick` lowers and `unfinished` does not.
    let lowered_with_body = summary["lowered_with_body"].as_u64().unwrap();
    let percent = summary["coverage_percent_with_body"].as_u64().unwrap();
    assert_eq!(percent, lowered_with_body * 100 / 2, "{}", run.describe());
    // The stubs all lower, so the plain figure is the flattering one.
    assert!(
        summary["coverage_percent"].as_u64().unwrap() >= percent,
        "{}",
        run.describe()
    );
    Ok(())
}

/// Every function a stub: there is no ratio to report, and `null` says so
/// where `0` would claim the analysis failed on all of them.
#[test]
fn a_tree_of_stubs_has_no_with_a_body_percentage() -> io::Result<()> {
    let project = Project::new()?;
    let file = project.write("stubs.py", "def a(): ...\ndef b():\n    pass\n")?;
    let run = project.check(&file, &["--json"])?;
    let summary = &run_of(&run.stdout)["summary"];
    assert_eq!(summary["trivial_functions"], 2, "{}", run.describe());
    assert_eq!(summary["lowered_with_body"], 0, "{}", run.describe());
    assert!(
        summary["coverage_percent_with_body"].is_null(),
        "{}",
        run.describe()
    );
    Ok(())
}

#[test]
fn report_prints_exact_both_ways_and_the_stubs_by_shape() -> io::Result<()> {
    let project = Project::new()?;
    let file = project.write("shapes.py", SHAPES)?;
    let run = project.check(&file, &["--json"])?;
    let saved = project.write("run.json", &run.stdout)?;

    let report = project.run(&["report", saved.to_str().unwrap()])?;
    assert_eq!(report.code, EXIT_CLEAN, "{}", report.describe());
    let text = &report.stdout;
    assert!(text.contains("with a body"), "{}", report.describe());
    assert!(text.contains("exact with no body"), "{}", report.describe());
    for shape in ["docstring", "pass", "ellipsis"] {
        assert!(
            text.lines()
                .any(|line| line.trim_start().starts_with(shape)),
            "{shape} is missing from the stub table\n{}",
            report.describe()
        );
    }

    let json = project.run(&["report", saved.to_str().unwrap(), "--json"])?;
    let picture: Value = serde_json::from_str(&json.stdout).expect("a JSON picture");
    let exact = picture["by_kind"]["exact"].as_u64().unwrap();
    let with_body = picture["exact_with_body"].as_u64().unwrap();
    let without: u64 = picture["exact_without_body"]
        .as_object()
        .unwrap()
        .values()
        .map(|n| n.as_u64().unwrap())
        .sum();
    assert_eq!(exact, with_body + without, "{}", json.describe());
    assert_eq!(without, 3, "{}", json.describe());
    Ok(())
}
