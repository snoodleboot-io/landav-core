# The soundness fixture corpus

Every function here is run by `tools/soundness/oracle.py` in CI, and a run
that takes more steps than its reported bound allows fails the build
(`LAN-149`).

These files exist because no real corpus checks anything symbolic yet. On
both the private application corpus and the standard library, every complete
bound landav reports is a constant: a cost that grows with its input is always
`partial` there, held up by calls. Size-dependent complete bounds come from
code like this, so this is where the oracle earns its keep.

## Writing a fixture

* Annotate every parameter: `int`, `bool`, `str`, or a sequence of `int` or
  `str` (`list[int]`, `Sequence[int]`, `tuple[int, ...]`). The oracle drives a
  function from its annotations, and CI runs with `--strict`, so a function it
  cannot drive fails the job.
* Keep it module-level, undecorated, and free of builtins priced by a
  signature row (`sum`, `sorted`, `.append`). The oracle counts one step for
  such a call where the engine counts its cost, and CI also runs with
  `--exact-met`: an exact bound must be met at every input.
* A function that gets a `partial` bound today is fine to keep. It is not
  checked until the engine can say something complete about it, and then it
  is checked without anyone remembering to.

`landav check --json tools/soundness/corpus` shows what each one gets.
