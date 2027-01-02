# The transcript for the universal bound

The input to [check.cpp](check.cpp) records only choices. A reader supplies the formulas and the interval bounds in Sections 8–10 of the [article](../../pessimal-packing.pdf). Each file is a complete instance of the following format after decompression with `xz -dc`. The uncompressed stream from `proof.cpp` built with `-DSTREAM` uses the same format.

## Numbers and units

A byte is an unsigned octet. A word is four bytes representing an unsigned integer in little-endian order. There is no padding, header or final sentinel. Vertices and edges are indexed from 0. The part number $`j`$ is a separate argument to the reader and ranges from 0 through 15.

| Unit | Denominator | Use |
| --- | ---: | --- |
| $`1/Q`$ | $`2^{22}`$ | Box endpoints |
| $`1/G`$ | $`2^{13}`$ | Positions along lines |
| $`1/U`$ | $`8QG=2^{38}`$ | Affine coordinates |
| $`1/U^2`$ | $`2^{76}`$ | Determinants |
| $`1/P`$ | $`2^{23}`$ | Rounded coefficients, right sides and area budget |

Here $`P`$ denotes the article's $`\mathsf P`$, distinct from the inscribed polygon. The threshold is $`T=22/25`$, and $`\ell=579/400`$. All division of nonnegative integers rounds down unless a ceiling is specified.

## Roots, splits and leaves

Every stream consists of two trees in order. The first covers the eight-point case, the second the twelve-point case. Both use seven closed integer intervals in order $`D,x,y,a,b,c,h`$. Each interval represents **every real number** between its endpoints after division by $`Q`$.

* For eight points take the second range in Lemma 12. Retain points 1, 2, 4, 5, 7, 8, 10, 11 in Table 3 and renumber them consecutively from 0.
* For twelve points put $`l=\lfloor Q\ell\rfloor`$ and $`v=2Q-l`$. In part $`j`$ take the interval for $`D`$ from $`l+\lfloor jv/16\rfloor`$ to $`l+\lfloor(j+1)v/16\rfloor`$ in grid units. Round the other endpoints of the first range in Lemma 12 outward. In particular, the interval for either $`b`$ or $`h`$ is symmetric with integer radius $`Q-\lfloor579Q/800\rfloor`$.

Read each tree in preorder. At each node apply the two passes of `restrict_box` and compute the upper bound $`E`$ for $`Pe`$ as in Section 10.1. The tag is one byte.

| Tag | Operation |
| --- | --- |
| 0 | Verify that the restrictions are inconsistent or the budget is negative. No payload. |
| 1–7 | Bisect coordinate `tag - 1` of the restricted box. Read the lower child, then the upper child. |
| 8–19 | Read `tag - 7` rows and verify their weighted sum. |
| 20–255 | Reject. |

For each split take the arithmetic mean of the two integer endpoints, truncated toward zero. Require a strictly interior split. Include the splitting point in both children. A split or a row leaf needs a nonempty restricted box with nonnegative budget. Reject depths above 151, counting each root at depth zero. Require a clean end of file immediately after the second tree. For two full binary trees the number of leaves equals the number of splits plus two.

## One row

Read the following fields in order. Each named byte occupies a separate octet.

| Bytes or words | Field | Meaning |
| --- | --- | --- |
| 1 byte | `mode` | 0 for two edges, 1 for a choice between consecutive pairs, 2 for a single-cap bound |
| 1 byte | `i` | Edge under test |
| 1 word | `weight` | Integer in $`[1,128P]`$ |

For mode 2 the row ends here. Its inequality is (46) multiplied by $`-1`$. The coefficient at $`i`$ is $`-P`$ in integer units. Every other coefficient is zero.

For modes 0 and 1 continue as follows.

| Bytes or words | Field | Meaning |
| --- | --- | --- |
| 1 byte | `k` | Vertex at the start of the proposed chord |
| 4 bytes | `l+ r+ l- r-` | Two edge indices for each sign of (48), in the order $`+,-`$ |
| 2 bytes | `a b` | Edge indices for the representation of $`-E_i`$ |
| 1 word | `t` | Integer between 0 and $`G`$. Use $`X=P_i+(t/G)E_i-P_k`$. |
| 4 words | `f0 f1 f2 f3` | Each lies in $`[0,8G]`$. For the corresponding edge $`j`$ in the four-index list, the point on its line is $`P_j+((f-4G)/G)E_j`$. |

Check every edge and vertex index against the current size, even if a later computation will ignore it. For mode 0 use edges $`a,b`$ in (51). For mode 1 use the triple $`b-1,b,b+1`$ cyclically and ignore the stored $`a`$. The sign of $`[-E_i,E_b]`$ determines which adjacent pair is needed at a given parameter point. The reader bounds both choices on the box. If the computed upper bound on the price $`p`$ is zero, the representation is immaterial. Thus a row has either 6 or 33 bytes.

## Acceptance

Reconstruct the rounded inequality from each row by Section 10.3. Use the full linear part and bound the absolute quadratic remainder in (55). Coordinates are divided only when the division is exact. All bounds on the left of (52) round up, and those on its right round down. The positive denominator and sign tests are required on the whole box. Use upper bounds on gaps, taking the two incident gaps to be zero. For each row $`\nu`$, let $`M_{\nu j}`$ and $`V_\nu`$ be these integer bounds at scale $`P`$.

The only test for accepting a weighted leaf is

```math
P\sum_\nu w_\nu V_\nu>
  E\max\left(0,\max_j\sum_\nu w_\nu M_{\nu j}\right).
```

Reject an equality. No numerical estimate made by the generator enters this comparison.

## The same choices in Lean

[The Lean reader](../lean/kernel/Emit.lean) puts the bytes of one row into a single natural number, with the low byte first. The box, the expression for each inequality and the arithmetic tests are Lean definitions. The proof checks the real inequality (54) using a finer scale for some products. It need not reproduce every intermediate rounding decision of the C++ or Swift program. Every comparison uses exact unbounded integers.

Lean needs a proof for each of seventeen initial boxes. It uses only the first copy of the eight-point tree. The [assembly check](../lean/kernel/assembly.py) verifies that all sixteen copies coincide and that the trees recovered from the independent proof pieces reproduce all bytes of the reference transcripts. The kernel accepts a proof by reducing the tests to true. The format checks and hashes serve as diagnostics.

## Why the integers fit

The estimates below concern the signed 128-bit arithmetic in the reader. The driver additionally enables signed overflow trapping. The checks apply after input ranges are validated and include intermediate values before a failed sign or size check. Counts of nodes and rows are much smaller in the supplied runs. Each part contains fewer bytes than $`2^{33}`$, and each counted node or row consumes at least one byte.

**Boxes.** Coordinates and intermediate interval endpoints in surviving boxes have magnitude below $`3Q`$. Intersections do not enlarge an interval. Before intersection, a quotient in the turn tests has numerator at most $`16Q^2`$ and a positive integer divisor. In the calculation of $`Pe`$, the integer $`t`$ after clipping the quadratic's maximizer is at most $`57Q`$ in magnitude. Thus even the scaled numerator is below $`2^{82}`$. The budget on either full range is less than $`P`$, since the two unrounded maxima are at most $`0.0976`$ and $`0.04`$.

**Affine forms.** Measure a scalar by the absolute constant plus the sum of absolute linear coefficients plus its error bound, in physical units. Use the larger coordinate norm for a vector. For an affine scalar without error this norm is its maximum absolute value on the parameter cube. The vertices have norm at most 2 from the root bounds. Thus an edge, a vertex difference and $`X`$ have norm at most 4. For $`X`$ use that its endpoint on the edge is a convex combination. A point on an edge line with parameter of magnitude at most 4 has norm at most 18. Two such points differ by at most 36, or 38 after subtracting $`X/2`$.

The determinant rule has norm at most twice the product of the two vector norms, including the error term. In integer units an ordinary determinant here is bounded by $`32U^2`$, a determinant of $`X`$ and an anchor by $`144U^2`$, and the determinant of the shifted difference and an edge by $`304U^2`$. These bounds also control the partial sums in evaluating each determinant.

**Ratios.** Let $`N,B`$ be the integer determinant forms of (56), with centers $`N_0,B_0`$. The lower bound on $`B`$ must be positive. Its norm is therefore less than $`2B_0`$. Even before any ratio check, $`z=\lfloor PN_0/B_0\rfloor`$ satisfies $`z\lVert B\rVert\le 2PN_0`$. The norm of the residual $`PN-zB`$ is at most $`96PU^2`$. Every divisor is a positive integer. In the three-edge case the initial middle coefficient can be as large as $`32PU^2`$, but is used only in minima before the size test. The two outer coefficients are checked before the coordinate refinement. The final upper bounds on the ratios, the $`q_j`$ and the price are all at most $`128P`$ in grid units.

**One inequality.** Use units $`PU^2`$. Each midpoint replacement of a coefficient costs at most twice $`128\cdot304`$, allowing for both the midpoint and its error. With both signs, the magnitude of the expression for $`L-2D`$ is bounded by $`2(144+2\cdot128\cdot304)+6<2^{18}`$. The bound on $`2C`$ has magnitude at most $`2\cdot128\cdot32`$. The price times the gap sum uses at most $`128\cdot3\cdot128\cdot32`$ before rounding. In the single-cap case the first rounded determinant is at most $`32P`$ and the second at most $`32U^2`$. Allowing for all ceilings and the addition of a denominator before division, the intermediate magnitudes are below $`2^{24}PU^2=2^{123}`$.

**Weighted sum.** At most four ordinary chord coefficients contribute to a column, along with the price and at most one product of the price with a $`q_j`$. A rounded entry has magnitude below $`2^{15}P`$. Both weights and absolute right sides are checked against $`128P`$. There are at most twelve rows and $`E\le P`$. Thus each side of the final comparison is less than $`2^{26}P^3=2^{95}`$ in magnitude.
