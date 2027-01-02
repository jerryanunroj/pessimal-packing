# Checking the universal packing bound

Sections 8 and 9 of the [article](../../pessimal-packing.pdf) associate a short list of boundary points to a hypothetical counterexample. They show that the areas outside the polygon satisfy linear inequalities. Section 10 and these files rule out every parameter choice at $`T=22/25`$.

## One command for the full calculation

Use Python 3.10 or newer and Clang with C++20 and signed 128-bit integers. No additional Python modules, numerical solver or precomputed data are needed. From this directory run

```bash
python3 stream.py --jobs 4
```

Omit `--jobs 4` to run the sixteen parts consecutively. The flag sets the maximum number of concurrent pipelines. Set `CXX` to choose the C++ compiler. The driver uses `-std=c++20 -O3 -ftrapv`, creates temporary executables, and requires both programs in each pipeline to finish successfully. Keep assertions enabled.

The first program proposes subdivisions, edges and integer weights. The second program, [check.cpp](check.cpp), reads them from a pipe. It uses only standard headers, includes no generator code, and reads no proposed numerical bounds. It reconstructs every closed box and every coefficient using integer arithmetic. A failed check ends the run. Only the full sixteen-part success report proves the stated finite coverage, subject to the correctness of the checker and its implementation of Section 10.

The [reference reports](results.txt) give the figures in Table 4. They contain 71,526,846 nodes, 35,748 leaves excluded geometrically and 35,727,691 leaves excluded by 171,919,819 inequalities. The largest set at a leaf uses twelve rows. Each part covers the same eight-point range and one sixteenth of the twelve-point range. The eight-point range is counted sixteen times. Different floating-point choices in the generator can lead to a different valid subdivision. The acceptance criterion is unchanged.

## Replaying saved choices

The separate reference data consist of `part-00.bin.xz` through `part-15.bin.xz` under `certificates/` at the project root. These files total 2,241,646,900 bytes compressed, or 5,416,452,765 bytes uncompressed. They are omitted from the small source archive. The first command above works without them.

If the reference data are available, check their hashes from the project root with `shasum -a 256 -c verification/universal/transcript.sha256`. Then from this directory use

```bash
python3 stream.py --read ../../certificates --jobs 4 --sanitize
```

This builds only [check.cpp](check.cpp), decompresses each file with `xz` and verifies both trees, including their endings. The flag `--sanitize` adds Clang's undefined-behavior checks and requires the sanitizer runtime. The same flag can be used with the generator. Without it, signed overflow trapping remains enabled.

To produce and check a new transcript, supply a **new** path.

```bash
python3 stream.py --save ../../new-certificates --jobs 4
python3 stream.py --read ../../new-certificates --jobs 4
```

The saved stream records exactly the choices emitted by [emit.hpp](emit.hpp). The driver compresses them with `xz -T1 -4c`, then decompresses them and runs the reader. The same files can be passed to the Lean proof generator with `--records`.

## Optional second implementation

With the saved data, `xz` and a Swift compiler supporting `Int128` and `InlineArray`, run

```bash
python3 replay_swift.py ../../certificates --jobs 4
```

Use `../../new-certificates` instead for a newly generated record. The command was tested with Swift 6.4. The [driver](replay_swift.py) builds [crosscheck.swift](crosscheck.swift) with `swiftc -O`, which retains integer overflow checks. Never use `-Ounchecked`. It first compares the root boxes and interval operations with rational arithmetic on 3,009 inputs. It then checks that part 0 is accepted intact and its eleven mutations are rejected. The full replay requires successful decompression, both complete trees and clean end of input in every part.

The Swift program uses no C++ code. It follows the same mathematical reduction and byte format. It completes the square to bound $`e`$, checks the interval restrictions and uses a stack for the subdivision. It also bounds the single-cap product in both orders and uses the centered ratio estimate for the three-edge rule. For each weighted sum it checks every vertex of the simplex in Lemma 11. The field `min_margin` is the smallest integer difference between the two sides of that final test over all weighted leaves in the part. The difference must be positive. See the [recorded replay](swift-results.txt).

## Guide to the programs

| Question | Starting point |
| --- | --- |
| Which continuous region must be covered? | Lemma 12, `root` and `restrict_box` in [check.cpp](check.cpp) |
| Can a whole box be ruled out geometrically? | Equations (41)–(44), `turns` and `restrict_box` |
| How are correlations retained between coordinates? | Equations (55) and (56), `Form`, `det` and `ratio` |
| Which inequality does a proposed direction imply? | Lemma 10, `Polygon::read_row` and `Polygon::ray` |
| Why does one weighted sum suffice? | Lemma 11 and `Polygon::bundle` |
| How can a reader implement a separate check? | [Stream format and arithmetic bounds](FORMAT.md) |
| Where is the additional implementation? | [Swift reader](crosscheck.swift) and [driver](replay_swift.py) |
| Where are choices made? | [proof.cpp](proof.cpp), [guide.cpp](guide.cpp), [forms.hpp](forms.hpp), [pack.hpp](pack.hpp) and [search.inc](search.inc) |
| How does the generator test a choice before sending it? | [shapes.hpp](shapes.hpp) and [verify.hpp](verify.hpp) |

## Further checks

Run these three with the distributed source alone.

```bash
python3 identities.py
python3 rounding.py
python3 audit.py
```

* [identities.py](identities.py) verifies both polygon areas, the four added triangle areas and eight turn identities. These are polynomials of degree at most two in seven variables. Their values at zero, the fourteen signed unit vectors and the 21 sums of two different unit vectors determine all coefficients. The program also derives the two incompatible inequalities in Section 9.3 with exact fractions.
* [rounding.py](rounding.py) compares root formation and box intersections in the C++ reader against a rational implementation on 1,089 inputs. One test has a real upper bound strictly between two adjacent grid points. Section 10.1 explains why it must be rounded up.
* [audit.py](audit.py) evaluates the inequalities in [audit-sample.txt](audit-sample.txt) at the distinct corners and midpoint of each box. It solves the edge equations directly in rational arithmetic at each point. It checks 126,042 row evaluations over 168 boxes, including 19,608 single-cap bounds. All three modes and all twelve row counts occur.

With the reference data, also run

```bash
python3 samples.py ../../certificates --jobs 4
python3 rejections.py ../../certificates
```

[samples.py](samples.py) temporarily adds trace output to a copy of the reader. For each twelve-point tree it takes the first weighted leaf of every size encountered. It does the same for the first eight-point tree. It compares the resulting data with the included sample. For a newly generated transcript, use `--output NEWFILE` and then `python3 audit.py NEWFILE`. [rejections.py](rejections.py) accepts the first intact part and requires rejection of eleven mutations made in memory. The corner checks and corruption tests are diagnostics. The proof uses the reader's bounds on entire boxes.

## Scope of the computation

The C++ and Swift readers check finite coverage. They rely on the geometric and interval arguments in the article. The [Lean development](../lean/README.txt) proves those arguments and checks the tree using kernel reduction. The [statements](../lean/Manuscript/Statements.lean) use only Mathlib. In particular the quantifier in `universalBound` ranges over all compact convex sets in the plane with nonempty interior.
