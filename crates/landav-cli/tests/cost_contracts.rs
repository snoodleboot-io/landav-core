//! LAN-9, end to end: a `@cost` declaration is checked and fails the build.
//!
//! This is R1 exit criterion 1 — "`@cost` contracts parse, check and fail CI"
//! — as an executable check.
//!
//! | behaviour | asserted by |
//! |---|---|
//! | a declaration that holds is clean | [`a_declaration_that_covers_the_derived_bound_is_clean`] |
//! | a declaration that does not hold fails | [`a_declaration_the_code_breaks_fails_the_run`] |
//! | the outcome is its own tag, not `findings` | [`a_failed_contract_has_its_own_outcome_tag`] |
//! | the exit code does not depend on `--json` | [`the_exit_code_is_the_same_without_json`] |
//! | a malformed declaration never passes | [`an_unreadable_declaration_fails_rather_than_being_ignored`] |
//! | an unchecked declaration fails closed | [`a_declaration_on_an_underivable_function_fails_closed`] |
//! | a partial bound still convicts when the derived part alone breaks it | [`a_partial_bound_whose_derived_part_breaks_the_contract_is_a_violation`] |
//! | no declaration means no contract block | [`a_function_without_a_declaration_carries_no_contract`] |
//! | a compound logarithm decides rather than refusing | [`a_declaration_carrying_a_compound_logarithm_is_decided`] |
//! | the summary says why the run failed | [`the_summary_line_accounts_for_a_failed_contract`] |
//! | a run with no declaration reads as it always did | [`a_run_with_no_declaration_adds_nothing_to_the_summary`] |

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use common::Project;

/// The `contract` block of the single function in a `--json` run.
fn contract_of(run: &str) -> Option<serde_json::Value> {
    let parsed: serde_json::Value = serde_json::from_str(run).expect("the run is JSON");
    parsed["functions"]
        .as_array()
        .and_then(|functions| functions.first())
        .and_then(|function| function.get("contract"))
        .cloned()
}

/// The run-level outcome tag.
fn outcome_of(run: &str) -> String {
    let parsed: serde_json::Value = serde_json::from_str(run).expect("the run is JSON");
    parsed["outcome"].as_str().unwrap_or_default().to_owned()
}

#[test]
fn a_declaration_that_covers_the_derived_bound_is_clean() {
    // Arrange — a linear function declared as quadratic. The declaration is
    // loose, and a loose declaration holds.
    let project = Project::new().unwrap();
    let target = project
        .write(
            "linear.py",
            "@cost(\"n^2\")\ndef walk(n: int) -> int:\n    total = 0\n    for _ in range(n):\n        total += 1\n    return total\n",
        )
        .unwrap();

    // Act
    let run = project.check(&target, &["--json"]).unwrap();

    // Assert
    let contract = contract_of(&run.stdout).expect("a contract block");
    assert_eq!(contract["verdict"], "honoured", "{}", run.stdout);
    assert_eq!(contract["declared"], "n^2");
    assert_eq!(
        run.code,
        0,
        "a declaration that holds is clean: {}",
        run.output()
    );
}

#[test]
fn a_declaration_the_code_breaks_fails_the_run() {
    // Arrange — a nested loop declared as linear.
    let project = Project::new().unwrap();
    let target = project
        .write(
            "quadratic.py",
            "@cost(\"n\")\ndef pairs(n: int) -> int:\n    total = 0\n    for _ in range(n):\n        for _ in range(n):\n            total += 1\n    return total\n",
        )
        .unwrap();

    // Act
    let run = project.check(&target, &["--json"]).unwrap();

    // Assert
    let contract = contract_of(&run.stdout).expect("a contract block");
    assert_eq!(contract["verdict"], "violated", "{}", run.stdout);
    assert_ne!(run.code, 0, "a broken contract must fail: {}", run.output());
}

#[test]
fn a_failed_contract_has_its_own_outcome_tag() {
    // Arrange — a rule firing and a failed contract share an exit code, so
    // the tag is the only thing that tells a consumer which happened.
    let project = Project::new().unwrap();
    let target = project
        .write(
            "quadratic.py",
            "@cost(\"n\")\ndef pairs(n: int) -> int:\n    total = 0\n    for _ in range(n):\n        for _ in range(n):\n            total += 1\n    return total\n",
        )
        .unwrap();

    // Act
    let run = project.check(&target, &["--json"]).unwrap();

    // Assert
    assert_eq!(
        outcome_of(&run.stdout),
        "contract-violated",
        "{}",
        run.stdout
    );
}

#[test]
fn the_exit_code_is_the_same_without_json() {
    // Arrange — the check happens in the walk, not in the JSON collector, so
    // the gate cannot depend on the output format.
    let project = Project::new().unwrap();
    let target = project
        .write(
            "quadratic.py",
            "@cost(\"n\")\ndef pairs(n: int) -> int:\n    total = 0\n    for _ in range(n):\n        for _ in range(n):\n            total += 1\n    return total\n",
        )
        .unwrap();

    // Act
    let with_json = project.check(&target, &["--json"]).unwrap();
    let without = project.check(&target, &[]).unwrap();

    // Assert
    assert_eq!(
        with_json.code,
        without.code,
        "the gate must not depend on `--json`: {}",
        without.output()
    );
    assert_ne!(without.code, 0);
}

#[test]
fn an_unreadable_declaration_fails_rather_than_being_ignored() {
    // Arrange — the silent failure this guards against: a user who writes a
    // broken contract and sees exit 0 has been told their bound holds.
    let project = Project::new().unwrap();
    let target = project
        .write(
            "broken.py",
            "@cost(\"n^\")\ndef walk(n: int) -> int:\n    return n\n",
        )
        .unwrap();

    // Act
    let run = project.check(&target, &["--json"]).unwrap();

    // Assert
    let contract = contract_of(&run.stdout).expect("a contract block");
    assert_eq!(contract["verdict"], "unreadable", "{}", run.stdout);
    assert_ne!(run.code, 0, "{}", run.output());
}

#[test]
fn a_declaration_on_an_underivable_function_fails_closed() {
    // Arrange — a `while` the engine cannot bound leaves a partial bound, and
    // the regions it could not account for are exactly the ones that might
    // break the contract. So it does not pass.
    let project = Project::new().unwrap();
    let target = project
        .write(
            "partial.py",
            "@cost(\"n\")\ndef spin(n: int) -> int:\n    total = 0\n    while total < n:\n        total += 1\n    return total\n",
        )
        .unwrap();

    // Act
    let run = project.check(&target, &["--json"]).unwrap();

    // Assert
    let contract = contract_of(&run.stdout).expect("a contract block");
    assert_eq!(contract["verdict"], "not-checked", "{}", run.stdout);
    assert_ne!(run.code, 0, "{}", run.output());
}

#[test]
fn a_partial_bound_whose_derived_part_breaks_the_contract_is_a_violation() {
    // Arrange — a nested loop the engine derives, and after it a `while` it
    // cannot. The bound is partial, so the previous behaviour was
    // `not-checked`: a real finding lost to a hole somewhere else in the
    // function.
    //
    // The nested loop alone already costs more than the declaration allows,
    // and the algebra has no subtraction, so no value of the unanalysed region
    // can bring the total back under. That is a violation and is reported as
    // one, with no hole filled.
    let project = Project::new().unwrap();
    let target = project
        .write(
            "mixed.py",
            "@cost(\"n\")\ndef pairs_then_spin(n: int) -> int:\n    total = 0\n    for _ in range(n):\n        for _ in range(n):\n            total += 1\n    while total < n:\n        total += 1\n    return total\n",
        )
        .unwrap();

    // Act
    let run = project.check(&target, &["--json"]).unwrap();

    // Assert
    let contract = contract_of(&run.stdout).expect("a contract block");
    assert_eq!(contract["verdict"], "violated", "{}", run.stdout);
    assert!(
        contract["detail"]
            .as_str()
            .unwrap_or_default()
            .contains("analysed part"),
        "the detail should say the conviction rests on the derived part: {}",
        run.stdout
    );
    assert_ne!(run.code, 0, "{}", run.output());
}

#[test]
fn a_declaration_carrying_a_compound_logarithm_is_decided() {
    // Arrange — `log(n*m)` on the declared side used to make the whole
    // contract `not-checked`, because the comparator refused a logarithm whose
    // argument was not a bare variable. `LAN-19`'s normalisation splits it
    // into `log n + log m`, so this is now answered: a linear loop is not
    // covered by a logarithm, whatever the logarithm is of.
    let project = Project::new().unwrap();
    let target = project
        .write(
            "logdecl.py",
            "@cost(\"log(n*m)\")\ndef walk(n: int, m: int) -> int:\n    total = 0\n    for _ in range(n):\n        total += 1\n    return total\n",
        )
        .unwrap();

    // Act
    let run = project.check(&target, &["--json"]).unwrap();

    // Assert — a decided verdict, not a refusal.
    let contract = contract_of(&run.stdout).expect("a contract block");
    assert_eq!(contract["verdict"], "violated", "{}", run.stdout);
    assert_ne!(run.code, 0, "{}", run.output());
}

#[test]
fn the_summary_line_accounts_for_a_failed_contract() {
    // Arrange — a failed contract is its own outcome and not a finding, so
    // without this clause the summary read `0 finding(s), ..., 0 inconclusive`
    // beside exit 1, which reads as a defect in the tool. The summary is one
    // line and often the only line read.
    let project = Project::new().unwrap();
    let target = project
        .write(
            "quadratic.py",
            "@cost(\"n\")\ndef pairs(n: int) -> int:\n    total = 0\n    for _ in range(n):\n        for _ in range(n):\n            total += 1\n    return total\n",
        )
        .unwrap();

    // Act
    let run = project.check(&target, &[]).unwrap();

    // Assert
    let summary = run
        .stdout
        .lines()
        .chain(run.stderr.lines())
        .find(|line| line.starts_with("landav:"))
        .unwrap_or_default()
        .to_owned();
    assert!(
        summary.contains("contracts: 0 of 1 honoured (1 violated)"),
        "the summary must account for the exit code: {summary}"
    );
    assert_ne!(run.code, 0, "{}", run.output());
}

#[test]
fn a_run_with_no_declaration_adds_nothing_to_the_summary() {
    // A project that has not adopted contracts reads the summary it always
    // read, rather than a `0 of 0` nobody asked for.
    let project = Project::new().unwrap();
    let target = project
        .write(
            "plain.py",
            "def walk(n: int) -> int:\n    total = 0\n    for _ in range(n):\n        total += 1\n    return total\n",
        )
        .unwrap();

    let run = project.check(&target, &[]).unwrap();

    assert!(
        !run.stdout.contains("contracts:") && !run.stderr.contains("contracts:"),
        "{}",
        run.output()
    );
    assert_eq!(run.code, 0, "{}", run.output());
}

#[test]
fn a_declaration_that_holds_is_still_counted_in_the_summary() {
    // On the line from the first declaration onward, so a CI job watching the
    // number sees it the day it drops.
    let project = Project::new().unwrap();
    let target = project
        .write(
            "linear.py",
            "@cost(\"n^2\")\ndef walk(n: int) -> int:\n    total = 0\n    for _ in range(n):\n        total += 1\n    return total\n",
        )
        .unwrap();

    let run = project.check(&target, &[]).unwrap();

    assert!(
        run.output().contains("contracts: 1 of 1 honoured"),
        "{}",
        run.output()
    );
    assert_eq!(run.code, 0, "{}", run.output());
}

#[test]
fn a_text_run_says_why_the_contract_failed() {
    // Arrange — the author declared this bound, so the run owes them a
    // sentence about it and not only an exit code.
    let project = Project::new().unwrap();
    let target = project
        .write(
            "quadratic.py",
            "@cost(\"n\")\ndef pairs(n: int) -> int:\n    total = 0\n    for _ in range(n):\n        for _ in range(n):\n            total += 1\n    return total\n",
        )
        .unwrap();

    // Act — no `--json`, and no `--bounds` either.
    let run = project.check(&target, &[]).unwrap();

    // Assert
    let output = run.output();
    assert!(output.contains("contract violated"), "{output}");
    assert!(output.contains("@cost(\"n\")"), "{output}");
    assert!(output.contains("pairs"), "{output}");
}

#[test]
fn a_function_without_a_declaration_carries_no_contract() {
    // Arrange — the absence of the block must mean "nothing was declared" and
    // never "the declaration passed".
    let project = Project::new().unwrap();
    let target = project
        .write(
            "plain.py",
            "def walk(n: int) -> int:\n    total = 0\n    for _ in range(n):\n        total += 1\n    return total\n",
        )
        .unwrap();

    // Act
    let run = project.check(&target, &["--json"]).unwrap();

    // Assert
    assert!(contract_of(&run.stdout).is_none(), "{}", run.stdout);
    assert_eq!(run.code, 0, "{}", run.output());
}
