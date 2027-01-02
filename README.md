# The Packing Density of the Regular Heptagon and a Universal Lower Bound

**Jerry Anunrojwong** · Yale School of Management

[Paper on SSRN](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7878179) · [Paper (PDF)](pessimal-packing.pdf) · [LaTeX source](pessimal-packing.tex) · [Proof map](context/Proof-map.md) · [Verification guide](verification/README.md)

How much of the plane can we cover with congruent copies of a convex body if their interiors must be disjoint? The regular heptagon \(H_7\) is conjectured to have the lowest packing density of all plane convex bodies.

Write \(\delta(K)\) for the supremum of packing densities of \(K\) and \(\delta_{\mathrm{DL}}(K)\) for the supremum over double-lattice packings. A double-lattice packing places copies on two translates of the same lattice, with the copies in one family turned through 180°.

**The regular heptagon.** We prove that the double-lattice packing in Figure 1 is optimal among all packings of the regular heptagon, including nonperiodic ones. Up to congruence, it is the unique doubly periodic maximizer. The exact packing density is

$$
\delta(H_7)=\delta_{\mathrm{DL}}(H_7)
=\frac{2}{97}\left(-111+492\cos(\pi/7)-356\cos^2(\pi/7)\right)
=0.892690686126508\ldots.
$$

**All convex bodies.** We prove that every plane convex body admits a double-lattice packing covering at least 88% of the plane. The proof gives a uniform positive margin above 88%. Combining the two results and taking both infima over all plane convex bodies gives

$$
\frac{22}{25}<\inf_K\delta_{\mathrm{DL}}(K)
\le \inf_K\delta(K)\le \delta(H_7).
$$

Whether either infimum equals the heptagon density remains open.

## Reading the paper

Start with Figure 1. Two neighboring triangles of centers have the same average area as a parallelogram inscribed in one copy. Section 2 explains the construction common to both proofs. The two arguments can then be read separately.

* **Regular heptagon.** Figure 3 shows how a slide transfers area between two triangles. Figure 6 gives the geometric construction behind the correction. Sections 6 and 7 treat all nine contact patterns by a common polynomial argument. Section 7.4 gives uniqueness among doubly periodic maximizers.
* **All convex bodies.** Sections 8–10 use the area of overlap with translates to locate two rectangles. Section 9.3 works through an example in which two directions together require more area than the body has. Lemma 12 verifies that suitable inequalities cover all the remaining possibilities.
* **Sharpness.** Section 11 identifies area lost by using a cap's height without the location where it is attained.

## Building the article

The source uses the supplied `informs3.cls` and `informs2014.bst` with [references.bib](references.bib). All ten figures are drawn in TikZ. Use a TeX installation with pdfLaTeX, BibTeX and latexmk. From this folder run

```bash
set -e
mkdir -p build
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build pessimal-packing.tex
cp build/pessimal-packing.pdf .
```

## Checking the proofs

The [Lean statements](verification/lean/Manuscript/Statements.lean) define the two densities and the packing in Figure 1 using only Mathlib. [Manuscript.lean](verification/lean/Manuscript.lean) proves Theorem 1 in two ways and proves the local corollary. For Theorem 2 the same file gives the implication from the finite coverage lemma. The full build checks that lemma and finishes with `Pessimal.Certified.paper` in [Complete.lean](verification/lean/kernel/Complete.lean).

Lean’s kernel verifies the large arithmetic calculation by reduction. The project uses no `native_decide` or added axioms. The [Lean verification record](verification/lean/results.txt) gives the axiom lists and the results of independent checks. In a local copy with a trusted, completed build at `verification/lean/.proof`, the following command reads that build, checks the types of the two final declarations and prints their axiom lists.

```bash
(cd verification/lean && sh statements.sh .proof)
```

The portable archive omits the compiled modules. The [verification guide](verification/README.md) distinguishes three useful checks.

* A [shorter Lean build](verification/lean/README.txt) verifies all geometric arguments, the heptagon calculation and the proof that the integer checker is sound.
* [Python](verification/heptagon/README.txt) reproduces the heptagon calculations. The [C++ programs](verification/universal/README.md) generate and verify the entire subdivision for the universal bound. A Swift reader can verify the same files.
* The [full Lean build](verification/lean/kernel-check.sh) checks every subdivision proof by kernel reduction. Allow several thousand CPU hours. The portable archive contains everything needed to generate the choices. The large reference transcripts are optional.

See the [guide to the Lean files](verification/lean/ROADMAP.md) and the [index of statements in paper order](verification/lean/Lemmas.lean) for individual lemmas. The [review notes](context/Review.md) identify points to check in the arguments.

Before rebuilding, run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS` here to check the files in the portable package.

## Use of AI

ChatGPT assisted with the proofs, the verification programs, the Lean formalization and the manuscript.
