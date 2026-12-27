# Lean proofs for heap splitting and greedy sum-free sets

[![Lean 4.19.0](https://img.shields.io/badge/Lean-4.19.0-4169A1)](lean-toolchain) [![Code licensed under MIT](https://img.shields.io/badge/Code-MIT-27744B)](LICENSE) [![Papers licensed under CC BY 4.0](https://img.shields.io/badge/Papers-CC%20BY%204.0-815091)](papers/LICENSE.md)

This project contains Lean 4 proofs for **all 36 numbered results** in two preprints by Masahiro Kono (The University of Tokyo). The [theorem guide](THEOREMS.md) maps each result to its Lean declarations and explains the scope of the proofs.

The heap-splitting game in the first paper comes from [yukicoder No. 3586 — Divide and Be Conquered](https://yukicoder.me/problems/no/3586).

| Preprint | Zenodo | Files |
|:---|:---|:---|
| *Who splits the heap? A three-value theorem and an inverse digit theorem* | [![Games DOI 10.5281/zenodo.25673747](https://zenodo.org/badge/DOI/10.5281/zenodo.25673747.svg)](https://doi.org/10.5281/zenodo.25673747) | [PDF](papers/games/paper.pdf) · [LaTeX](papers/games/main.tex) |
| *Greedy K-sum-free sets: a classification of the two-square model* | [![Squares DOI 10.5281/zenodo.25673800](https://zenodo.org/badge/DOI/10.5281/zenodo.25673800.svg)](https://doi.org/10.5281/zenodo.25673800) | [PDF](papers/squares/paper.pdf) · [LaTeX](papers/squares/main.tex) |

[Reproduce the checks](#reproduce-the-checks) · [Inspect the axiom report](axioms.txt) · [Cite the papers](papers/references.bib)

The 15 results in the first paper and the 21 in the second include the main classification theorems. The project also covers the deletion game in Section 4 of the first paper and two general tests for periodic sets in Section 2 of the second. The count excludes examples, experimental archives and unnumbered estimates.

Both preprints are version 1.0.0, published on Zenodo on December 27, 2026. Each manuscript is self-contained. To typeset one, run `tectonic main.tex` in its directory under `papers/`. The Lean proofs build independently of the manuscripts.

## Main results

* **Mixed games.** `Audit.SumGame.mixedXor` gives the winning criterion for a finite list of heaps with individual rules and protocols.
* **Heap splitting, opponent protocol.** `Audit.Game.threeValueTheorem` and `exceptionFormula` prove Theorem 3.1. `Audit.Greedy.physicalStones` translates this to the physical rules of Corollary 3.2.
* **Heap splitting, mover protocol.** `Audit.Digit.inverseLargeIff` and `inverseTwoIff` characterize when the canonical mex function has a digit representation (Theorem 4.2). `sharpPrefix` proves Theorem 6.1, and `prefixSharp` proves the sharpness family in Proposition 6.2. The proofs extend to the ternary example, physical rules, unboundedness, the endpoint test and the sharp shorter prefix test in Sections 7–8.
* **Two squares.** `Squares.classificationThree` proves Theorem 1.1(a). `Squares.classificationNoThree` proves part (b), with `Squares.classificationUnique` identifying the unique coefficients. The main coverage result is `Squares.Model.uniformCoverage`. The spacing proof uses the row-zero conclusion of this theorem before imposing collision avoidance.
* **Thresholds and extremal sets.** `Squares.stableMembership` and `Squares.sharpCutoff` give the sharp stabilization bound. `Squares.thirdIff` and `Squares.extremal` describe the third branch and the optimal maximum length. `Squares.fiveClassification` handles the entire five-length family, and `Squares.Small.through16` proves the finite classification through 16.
* **Two intervals.** `Strips.criterion` proves Proposition 9.3 for each threshold. `Strips.least`, `Strips.allThresholds` and `Strips.eventually` establish minimality of the period and the two uniform criteria.

The general statements quantify over all parameters satisfying their hypotheses. The finite classification uses a separate kernel-checked enumeration. Lean reads no experiment output or manuscript.

## Reproduce the checks

Install Git and [elan](https://github.com/leanprover/elan) with Lake on PATH. Clone this repository or unpack the source archive in a writable directory with a short path. Use the directory containing `lakefile.toml`. The project requires Lean 4.19.0 and locks Mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Keep `lake-manifest.json` in place. A fresh checkout requires network access for the locked packages. The cache command is optional and reduces the cost of building Mathlib.

```sh
lean --version
lake exe cache get Mathlib.Data.Nat.Find Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake build
lake env lean -j1 Verify.lean
```

For an automated comparison with [the recorded axiom output](axioms.txt), run `python verify.py` with Python 3.10 or later. On a machine with limited memory, use the following command after fetching the cache. Skip the separate `lake build` above when using this mode.

```sh
python verify.py --serial
```

This mode builds the 84 project modules in dependency order and sets `LEAN_NUM_THREADS=1` for the subprocesses. It also runs the default Lake target and checks Verify.lean. Use this mode for a fresh project build on a memory-constrained machine. It limits concurrency, with no hard limit on memory usage. `Subcubes.lean` disables asynchronous elaboration and splits its enumeration into 16 groups of 256 inputs.

Expect **483 theorem declarations**, including intermediate lemmas. The script checks the current source files against the list in Verify.lean and compares the transitive axiom sets with the stored record. The source inventory understands the plain namespace and theorem layout used here. If you introduce macros, anonymous declarations or new naming conventions, review the inventory code. The actual dependency check uses Lean's `#print axioms`. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The project uses no admitted proofs, custom axioms or native decision procedure. Here `decide +kernel` uses reduction checked by the Lean kernel. It is used for finite subcounts and numerical examples. Reproduction relies on the Lean kernel and trusted dependencies, including any binary cache used.

## Inspect a theorem

For example, to inspect both directions of the classification, open PartB.lean or create a local file with these commands and run it using `lake env lean -j1`. Keep any scratch files outside the project directory so the source inventory stays unchanged.

```lean
import PartB
import Through16

#print Squares.classificationNoThree
#print Squares.classificationUnique
#print axioms Squares.Model.uniformCoverage
#print axioms Squares.Small.through16
```

## Source layout

* Audit, Mover, Digits and DigitSumsets provide the two mex recursions and digit sumsets.
* Carry, CarryBounds, SafeCarries, ZeroBlocks and ActiveRules develop the split and carry tests.
* Coverage, Supply and InverseBinary prove the inverse theorem. Prefix and Sharpness treat the finite test.
* Greedy defines the common recursion. Stone changes coordinates for the game. Periodic handles arbitrary residue patterns and specializes to two squares.
* Disjunctive and Unbounded treat strategies and finite colorings. Endpoints, FixedArity, Physical, ShortTest and ShortSharp prove the tests for physical rules. Ternary and FirstChange concern additional binary moves.
* Squares and ThirdBranch analyze signed lattice sums, stability and the third row spacing. Residues and BoxTest connect modular sums to a bounded search.
* Rows, TagSums, Tags and Criteria give exact first-period tests. Gaps and LeastPeriod identify the period. Distinct, ResidueCount, Starts and Runs count the residues and runs.
* Recovery, Isolated and PartA recover the coefficients and prove the classification for sets containing 3.
* Seam through SecondPoint describe the block sumsets and force the gap tests. RowSums, Required, Layout and ExcludeM treat the spacing restrictions.
* Bands, Sweep, Bridges, BaseBand, UpperSweep, ActiveBands, ConsecutiveBands, FinalBand and AllHoles prove uniform coverage. ForcedSpacing and PartB assemble the classification.
* Rays, SharpCutoff, Maxima, Rank, Extremal and Thresholds handle the consequences in Sections 7 and 8. Five treats Proposition 9.1.
* Flags, SmallTable, Subcubes, SmallProof, Histogram, SmallTests, SmallSound and Through16 implement and justify the enumeration for Proposition 9.2.
* KeepOne treats the deletion game. PeriodicTools proves the finite-window and sandwich tests. IntervalSums, StripPeriod, TwoIntervals and StripThresholds prove Proposition 9.3.

## Check the correspondence with the papers

After building, run these three commands from the repository root. Each file states targets using the conventions in the papers and proves them from the library. The matching text files contain the expected axiom output.

~~~sh
lake env lean -j1 statement-checks/CheckGames.lean
lake env lean -j1 statement-checks/CheckSquares.lean
lake env lean -j1 statement-checks/CheckConsequences.lean
~~~

These 49 additional checks (20, 20 and 9 respectively) are separate from the 483 declarations in the library. They reuse the library definitions and proofs. Readers can compare the targets with the manuscripts using [the theorem guide](THEOREMS.md).

## Credits and citation

Use [the BibTeX entries](papers/references.bib) to cite the preprints. For the Lean software, see [CITATION.cff](CITATION.cff). The two Zenodo DOIs identify the papers. The software has its own version number.

OpenAI Codex assisted with mathematical reasoning, Lean proofs, documentation and verification. Anthropic Claude assisted with auditing the results and formalizing Lemma 5.1 of the first paper and the collision lengths of Proposition 8.1 of the second paper. The papers disclose the use of Google Gemini for English editing.

## License

Copyright (c) 2026 Masahiro Kono. The original Lean project, statement checks, verification programs and their software documentation are available under the [MIT License](LICENSE). Lean, Mathlib and other dependencies retain their own licenses.

The PDF and LaTeX files under [papers](papers/) are licensed separately under [CC BY 4.0](papers/LICENSE.md).
