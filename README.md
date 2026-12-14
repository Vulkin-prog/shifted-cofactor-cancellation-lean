# Shifted-cofactor cancellation and a multiplicity threshold for product representations

Lean 4 development for [Brice Pouly’s paper](https://doi.org/10.5281/zenodo.24578832). **Partial formalization.** The project is intended for one Palomar record. No registry submission has been made.

**Recovery is proved throughout the subcritical range on every widening window.** Theorem 1.2 now includes the question left open at the end of §7 and two independently growing dyads. Unique recovery and squarefreeness of the shifted cofactor hold simultaneously with positive probability. [Read the proof note](docs/recovery-proof.pdf) or inspect [`all_windows`](ShiftedCofactor/Recovery.lean) and the [sparse prediction limits](ShiftedCofactor/Signs.lean).

* The [coverage table and research log](docs/findings.md) map the ten source statements to the proofs and outstanding inputs. The cancellation direction of Theorem 1.1 remains open in this project.
* The [critical argument](docs/critical.md) gives a fourth-moment alternative to the normal approximation. The [message estimates](docs/side-information.md) give a stronger information bound and a sharp leading coefficient for general matrices.
* The [source index](docs/concordance.md), [related work](docs/related-work.md) and [finite examples](docs/audit.json) distinguish the original edition, the proposed improvements and the tests. The Zenodo manuscript remains unchanged.

The [optional two-point component](scripts/two_point/README.md) proves the affine cancellation input for both Liouville and Möbius on every widening harmonic window. It also proves the finite Gram bound uniformly in the active subset, bounded coefficients and common test for any fixed finite family of slopes. Its [Lean kernel report](docs/two-point.json) is separate from the main comparison.

## Verification

The toolchain is [Lean 4.37.0-rc2](lean-toolchain) with [pinned dependencies](lake-manifest.json). With these and the comparator installed, run

```sh
lake build
lake comparator --paranoid --json
python3 scripts/axioms.py
python3 scripts/check_sources.py
python3 scripts/audit.py
python3 scripts/replay.py /path/to/Shifted_Cofactor_Cancellation_LaTeX.zip
```

The last command runs the two original checks from the SHA-256-verified source ZIP. It needs mpmath and SymPy. See [the replay log](docs/replay.json).

The [independent interface](Challenge.lean) contains 75 comparison statements. Deliberate statement holes are confined to that file. [Solution](Solution.lean) uses the [proof library](ShiftedCofactor.lean). See [validation](docs/validation.json), the [six local kernel reports](docs/comparator-report.json), the [axiom inventory](docs/axioms.json) and the [local rendering check](docs/rendering.json). To rebuild the note see [the proof summary](docs/two-sided-recovery.md).

Software is licensed under [Apache-2.0](LICENSE). The source paper, headings and explanatory note are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). OpenAI Codex (GPT-6) prepared the development and research notes at the author's request. See [NOTICE](NOTICE) for upstream projects.
