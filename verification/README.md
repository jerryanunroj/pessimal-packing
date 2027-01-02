# Checking the two packing proofs

[Paper](../pessimal-packing.pdf) · [Proof map](../context/Proof-map.md) · [Formal statements](lean/Manuscript/Statements.lean) · [Lean guide](lean/README.txt) · [Review notes](../context/Review.md)

Start in `verification/`. Each command block that changes folders uses a subshell. Run with a clean copy of the sources and keep Python assertions enabled.

| What you want to verify | Where to start |
| --- | --- |
| Theorem 1, its equality case, Corollary 1 and all the geometry for Theorem 2 | Part 1 |
| All of these together with the proof of finite coverage, entirely in Lean | Part 2 |
| The algebra and coefficient signs in Sections 2–7 | Part 3 |
| The complete calculation in Section 10 on a smaller machine | Part 4 |

## 1. Build the Lean arguments

The [definitions](lean/Manuscript/Statements.lean) import only Mathlib. In particular, `regularHeptagon` quantifies over every packing by isometric images with disjoint interiors. Its conclusion includes the displayed packing, the bound for moving observation disks and congruence of every doubly periodic maximizer. The statement `universalBound` uses all compact convex sets with nonempty interior.

Use Elan, Git and a C toolchain. The project pins [Lean](lean/lean-toolchain) and [Mathlib](lean/lake-manifest.json). The first command in the Lean directory requests the cache for the [Mathlib imports](lean/imports.txt) and their dependencies. It may need network access.

```bash
(
  set -e
  cd lean
  xargs lake exe cache get < imports.txt
  lake build Pessimal
  lake env lean -DwarningAsError=true Audit.lean
  sh statements.sh
  lake env lean -DwarningAsError=true Lemmas.lean
)
```

[Manuscript.lean](lean/Manuscript.lean) contains `theorem_one`, `theorem_one_by_windows` and `corollary`. The first two use different global arguments and share the local inequality. `theorem_two_of_finite_lemma` still takes the [coverage lemma](lean/Certificate/Finitary.lean) as a hypothesis. The project proves that the [integer test](lean/Certificate/Tree.lean) suffices to establish that lemma. This build does not run the large test.

The last two commands print the main statements and the [intermediate results](lean/Lemmas.lean) in the order of the paper. [Audit.lean](lean/Audit.lean) traces theorem dependencies, checks the routes through the proof and rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`. To check the bundled proof export with six checkers from the pinned Lean distribution, run the following with Python 3.10 or newer and `xz` installed. Omit `--bundled` to regenerate the export from source.

```bash
(cd lean && sh check-exports.sh --bundled)
```

## 2. Include every finite proof in Lean

Use the same setup as in Part 1, Python 3.10 or newer and a C++20 compiler with signed 128-bit integers. The quick test checks the entire eight-point case and stops there.

```bash
(cd lean && sh kernel-check.sh 2 --phase sample --work .sample)
```

The full replay is much larger. Allow several thousand CPU hours and at least 60 GB of free space beyond the ordinary build. The following starts a fresh run with four workers. For a cluster or a restartable run, use the [staged instructions](lean/README.txt).

```bash
(cd lean && sh kernel-check.sh 4 --work .replay && sh statements.sh .replay)
```

The generator suggests splits and inequalities. Each proof must type-check using ordinary Lean kernel reduction. The [last step](lean/kernel/Complete.lean) combines seventeen range proofs, the proof of soundness and the geometric arguments. Require the final `PASS` and inspect the axiom reports, including `Pessimal.Certified.paper`. The result contains no hypothesis about a transcript or a checker. It also proves the strict lower endpoint in (1). See the [Lean file guide](lean/ROADMAP.md) and [reference results](lean/results.txt).

A full run reads the same subdivision as the programs in Part 4 when using the reference choices. The latter programs repeat the eight-point tree sixteen times. Lean uses it once. Thus its 17 roots contain 71,526,291 nodes and 171,919,654 inequalities.

For a second check with limited memory, [Section 6 of the Lean guide](lean/README.txt) explains how to verify the proof one block at a time. The [additional check of the joins](lean/kernel/Steps.lean) turns each step into an implication and verifies that substituting the earlier proofs recovers its original proof term. Section 7 of the same guide explains how to [compare an assembled export](lean/kernel/compare.py) with the exports of the individual blocks and joining steps.

## 3. Reproduce the heptagon calculations

Use Python 3.10 or newer. The four primary scripts need only the standard library.

```bash
(
  set -e
  cd heptagon
  python3 geometry.py
  python3 scalars.py
  python3 patterns.py
  python3 coefficients.py
)
```

The last command checks 18 orientation triangles, 87 polynomials and 3,132 ordinary coefficients. Lemma 8 explains why 71 pure-power coefficients vanish exactly. Every other coefficient exceeds $`0.030`$. Lean also proves the count and the sign assertions in [KernelH/Counts.lean](lean/KernelH/Counts.lean).

The additional checks use `python-flint` and `sympy`. The versions used here were 0.9.0 and 1.14.0, respectively.

```bash
(
  set -e
  cd heptagon
  python3 independent.py
  python3 compare.py
  python3 identities.py
)
```

The first two recover the same coefficients by interpolation in ball arithmetic and check inclusion of every interval. The third verifies the slide, closure and half-angle identities symbolically. See the [heptagon guide](heptagon/README.txt) and [reference output](heptagon/checks.txt).

## 4. Reproduce the subdivision without Lean

Use Python 3.10 or newer and a Clang C++20 compiler with signed 128-bit integers. The last command is the full calculation. It generates evidence in memory and streams it into a separate checker. It needs no saved data.

```bash
(
  set -e
  cd universal
  python3 identities.py
  python3 rounding.py
  python3 audit.py
  python3 stream.py --jobs 4
)
```

The checker must accept all sixteen parts. The recorded run covers 71,526,846 nodes with 35,727,691 weighted leaves and 35,748 geometric exclusions. Table 4 gives the remaining totals. The first three commands check identities, box restrictions and a rational sample. The reader tests every box in the final calculation.

With the separate data in `../certificates/` and `xz` installed, the following checks the stored choices without running the search.

```bash
python3 universal/stream.py --read ../certificates --jobs 4
```

For an additional replay with a separate implementation and the saved data, use a Swift 6.2 or later compiler and run

```bash
python3 universal/replay_swift.py ../certificates --jobs 4
```

The [universal guide](universal/README.md) gives further tests and instructions for saving new data. The [format specification](universal/FORMAT.md) describes the reader and bounds its arithmetic. The [reference output](universal/results.txt) lists counts for each part.

## File integrity

Before rebuilding, run `shasum -a 256 -c SHA256SUMS` in this folder or in any one of its three subfolders. The manifests cover the distributed source, guides and reference output. The separate compressed data have their own [manifest](universal/transcript.sha256), with paths relative to the project root.
