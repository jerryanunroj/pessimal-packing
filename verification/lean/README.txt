The packing proofs in Lean
==========================

Read Manuscript/Statements.lean first. It uses only Mathlib and defines
the bodies, the two densities, the displayed packing and the four
propositions in the introduction. In particular, the disks in the upper
bound can move arbitrarily with their radius. ROADMAP.md connects the
paper's lemmas with the files and theorem names.

There are two builds.

1. The ordinary Lake build proves Theorem 1, including periodic
   uniqueness, in two ways. It proves the local corollary, the geometric
   and numerical lemmas and the soundness of the integer checker. The
   final implication for Theorem 2 still has one finite hypothesis.

2. The full build checks the finite proof and removes that hypothesis.
   Its final theorem Pessimal.Certified.paper gives all four propositions,
   including the strict inequality in (1). This calculation takes several
   thousand CPU hours. Use the sample below to test the installation.

All commands start in verification/lean. Use a fresh copy of the source
package. No cached Lean modules, solver, precomputed choices or particular
processor architecture are required. The commands target macOS or Linux.

1. Ordinary build
-----------------

Install Elan, Git and the usual C/C++ build tools. Use the pinned Lean
4.37.0-rc1 distribution. The manifest fixes the Mathlib revision and
transitive dependencies. Fetching them normally needs network access.

    xargs lake exe cache get < imports.txt
    lake build Pessimal
    lake env lean -DwarningAsError=true Audit.lean
    sh statements.sh
    lake env lean -DwarningAsError=true Lemmas.lean

The first command requests the cache for the Mathlib modules listed in
imports.txt and their dependencies. The shell script prints the main
definitions and theorem types. The last command prints the intermediate
lemmas in paper order. Both read existing modules.
Audit.lean checks the dependencies of every theorem in the source project
including private auxiliaries. See results.txt for the reference results.

Theorems in Pessimal.Manuscript

    theorem_one                  Delaunay proof of Theorem 1
    theorem_one_by_windows       second global proof of Theorem 1
    corollary                    local result, including strictness
    theorem_two_of_finite_lemma  Theorem 2 given Lemma 12 over real boxes
    theorem_two_of_coverage      Theorem 2 given the checked subdivision
    interval_of_coverage         equation (1) given that subdivision

2. Kernel replay
----------------

Use Python 3.10 or newer, including its lzma module, and a C++20 compiler
with signed 128-bit integers. Use PYTHON and CXX to select the programs.
The default commands are python3 and c++. Run one of the following from
this directory. The work directory for a fresh run must not already exist.

    sh kernel-check.sh 2 --phase sample --work .sample
    python3 kernel/refutations.py --work .sample

The sample checks the eight-point tree only. The second command accepts a
control and tests four false coverage claims. Each must be rejected by the
kernel, with no corresponding proof module or completion record written.
For two further checks of this sample, see Section 6.

For all seventeen roots, run

    sh kernel-check.sh 4 --work .replay

The number sets the parallelism. Allow at least 60 GB of free disk space
in addition to the ordinary build. The reference calculation has about
5.4 GB of proposed records and about as much partitioned input. Most of
the remaining space holds proof terms. Leave room for system files and
temporary output as well. On machines with a low open-file limit, raise
the soft limit before the replay if possible, for example with
ulimit -n 65536. Avoid launching many separate processes on a node.
Several kernel workers in one process share their initial environment.

The script uses ../universal/proof.cpp to generate the proposed splits,
test directions and weights. To skip the search, supply --records DIR
with the sixteen saved files part-00.bin.xz through part-15.bin.xz.
The portable package can regenerate them. See ../universal/README.md.

Add --exact to a fresh run to require the reference transcript hashes,
the reference partition hashes and a byte-for-byte reconstruction of
the input trees from the pieces. These are reproducibility tests. A
different valid proof can pass the kernel without matching the hashes.

The full run ends with PASS after the axiom reports. It creates
.replay/Complete.olean and .replay/logs/axioms.json. To inspect the
result or use it in a Lean file, run

    sh statements.sh .replay

For example, place these lines in a file named Query.lean

    module
    public import Complete

    #check Pessimal.Certified.paper
    #print axioms Pessimal.Certified.paper

Then run

    LEAN_PATH="$(lake env printenv LEAN_PATH):$PWD/.replay" lean Query.lean

See kernel/Complete.lean for the final proof.

3. Restartable or distributed replay
-------------------------------------

This is an alternative to the single full command. On one machine use

    sh kernel-check.sh 4 --phase prepare --work .replay
    sh kernel-check.sh 4 --phase blocks  --work .replay
    sh kernel-check.sh 4 --phase inspect --work .replay
    sh kernel-check.sh 2 --phase merge   --work .replay

For a cluster, prepare once. Run blocks in parallel on disjoint shards
of the same work directory, using the same project and Lean revision.
For instance, replace the blocks command above by two jobs

    sh kernel-check.sh 8 --phase blocks --shard 0/2 --work .replay
    sh kernel-check.sh 8 --phase blocks --shard 1/2 --work .replay

For n jobs use all k/n with k from 0 through n-1. Wait for every job to
succeed, then run inspect and merge. One can shard inspect in the same
way. The optional --blocks 0,1,2 selects particular blocks in either
phase. With no selection the script processes the entire partition.

The blocks phase resumes after interruption. Each worker writes its
completion marker only after checking and writing its module. Use

    sh kernel-check.sh --phase status --work .replay

to count available modules and list complete ranges. A status count is
not a proof. Partial merge with --roots 0,15,16 checks only those ranges.
Always run merge without --roots for the complete result. Treat the
work directory like any other build tree. Only reuse outputs you built
or verified yourself. To recheck an existing module use Section 5.

4. What the kernel checks
--------------------------

The integer predicate in Certificate/Tree.lean uses Lean's initial
library. A proof of Covered either supplies a finite tree and a proof
that check returns true, or gives proofs for both closed children. The
root boxes, tightening rules, children and arithmetic are defined in
Lean. The real implications are in the ordinary project.

kernel/slices.cpp partitions the proposed tree for parallel work.
kernel/Emit.lean is metaprogramming. It proposes expressions with literal
integers and passes each theorem to Lean's addDecl. At a direct subtree
the proof of check = true is Eq.refl true. This type-checks only if
the kernel can reduce the left-hand side to true. No compiled Boolean
result is admitted as a proof. The code in kernel/Parallel.lean checks
synchronously, with a separate evolving environment per block.

kernel/Scan.lean reads back each module. It matches the types exposed
to importers with the private theorem types and reconstructs each fork
and direct proof from the block inputs. At merge it also reads back
the terms joining those blocks into roots. It checks that each upper
tree uses exactly the intended consecutive pieces, once each in the
recorded order. These diagnostics do not replace kernel checking.

The upper trees give closedRange0 through closedRange16. Forest.lean
combines those theorems into Pessimal.Cert.verified. It uses no axioms.
Complete.lean applies the mathematical implications. The axiom check
allows only propext, Classical.choice and Quot.sound for the final
results. In statements.sh the two final type checks require finite
coverage and the four-part theorem with no extra premises. An axiom
report alone would also be consistent with a conditional implication.

The generator, file parser, scheduler and hashes are outside
the logical argument. They can make a build fail or select a different
proof. The kernel must still check that proof.

5. Additional checks
---------------------

To check the smaller source-project export with the six checkers in the
pinned toolchain, use one of

    sh check-exports.sh --bundled
    sh check-exports.sh

The first reads exports/pessimal.ndjson.xz using xz. The second builds
the project, compares the public theorem list with targets.txt and
generates a fresh export. The dependencies and license notices are
described in exports/NOTICE.txt. Neither export includes the large
proof of finite coverage. To inspect the exported terms directly, run

    python3 inspect_export.py --show Pessimal.Manuscript.regularHeptagon
    python3 inspect_export.py --show Pessimal.Manuscript.universalBound

The following commands use a completed replay. The first rechecks the
joining modules only. The second rechecks the small proof in block 0.
Omitting --blocks asks for a second kernel pass over every block, with
a cost comparable to the original computation. One may use --shard.

    python3 kernel/recheck.py joins --work .replay -j 2
    python3 kernel/recheck.py modules --work .replay --blocks 0 -j 1

For a self-contained export of a range, for instance the eight-point
tree, run

    python3 kernel/recheck.py ranges --roots 16 --work .replay --checker leanchecker-paranoid

Replace ranges --roots 16 by blocks --blocks 0 to export just one block.
Use --help for the other checkers. For the shortest complete twelve-point
range, the following uses all six. Exports go into .replay/exports.

    python3 kernel/recheck.py ranges --roots 15 --work .replay --checker all

Use --reuse to check a previously exported file, or --discard to remove
a new file after successful checking or comparison with --hashes.

A full export includes all proof terms for the final theorems. It can
be much larger than the build itself. On a machine with sufficient
memory and free space, use

    python3 kernel/recheck.py full --work .replay

The export inspection checks for all expected range and piece names and
the permitted axiom set. A separate --checker option asks for actual
proof checking. Budget for another full computation in that case.

If a compressed full export is available separately, the following
inspects the reference list of pieces without loading the proof into
Lean. It requires zstd on the search path.

    python3 inspect_export.py ../../certificates/complete.ndjson.zst --full --pieces 62008

Use --show Pessimal.Certified.paper to decode its type as well. That
option uses a temporary file for the uncompressed expression table
when combined with --full. Allow at least the uncompressed export size
in the temporary directory. To inspect the propositions without this
expense, use the small export or sh statements.sh after a build.

6. Checking blocks and joins separately
---------------------------------------

The following is an optional second pass on completed Lean modules.
It keeps the memory and disk cost of checking a large proof closer to
that of checking its individual blocks. Neither command generates a
packing proof. The full replay in Section 2 or 3 does that.

    python3 kernel/recheck.py blocks --work .replay --blocks 0 --checker nanoda --discard
    python3 kernel/steps.py --work .replay --roots 16 --checker nanoda

These examples cover the eight-point calculation. They also work with
--work .sample after the quick test in Section 2. To reproduce both
passes on all 4,260 reference blocks after Section 2, start with no block
exports in .replay/exports. The commands below check the input digests
against the reference manifest and discard each export only after the
chosen checker accepts it.

    python3 kernel/recheck.py blocks --work .replay --hashes kernel/blocks.sha256 --checker nanoda --discard -j 12
    python3 kernel/recheck.py blocks --work .replay --hashes kernel/blocks.sha256 --checker leanchecker --discard
    python3 kernel/steps.py --work .replay --checker all --out .steps

Each block export includes the underlying definitions and all dependencies
of the pieces. It must be free of axioms. Use -j for the thread count of
a multithreaded checker. Use --shard for parallel jobs on disjoint sets of
blocks, for example --shard 0/10 through --shard 9/10. Each job handles
one block at a time. Run the last command once, without a shard. It also
works independently of the two preceding commands. A valid subdivision
can differ from the reference one. In that case omit --hashes and its
argument.

The steps.py command reads the types of the checked pieces. For each later
proof the command replaces references to earlier proofs by variables of
precisely those types. For example, the step joining two child boxes
becomes a theorem with two premises. Substituting the two references
back must recover the original proof term and conclusion. The kernel
checks each implication in an environment that imports the ordinary
project alone. The requested checker receives the implications and
their dependencies. Use --out DIR to keep the export and its list of
premises. Each line of steps.map gives the exported name, original
name and names of its premises in order.

Use --checker all with recheck.py or steps.py for the six checkers from
the pinned toolchain. With no --roots, the steps.py command includes
Forest and Complete. It checks the order of dependencies and requires
every piece and every range to be used exactly once on the way to
Forest. This separate check of the implications relies on matching
the proof terms and their dependencies. Lean checks the unconditional
theorem directly during the original merge.

7. Comparing the assembled export with its pieces
------------------------------------------------

This optional comparison reads the actual proof terms in the assembled
export, including the bodies of private theorems. Here is a small test
after Section 2. Use a new directory for --out. If the range has already
been exported, skip the first command.

    python3 kernel/recheck.py ranges --work .sample --roots 16
    python3 kernel/steps.py --work .sample --roots 16 --out .steps16
    python3 kernel/compare.py .sample/exports/Blocks.R16.ndjson --work .sample --range 16 --steps .steps16

For the entire proof use the complete build, the full step export and
the full proof export from Section 5. Allow ample memory for the full
comparison. It stores 32 bytes per expression plus tables for names
and declarations, and exports every block again. Skip the first command
if you already produced .steps in Section 6.

    python3 kernel/steps.py --work .replay --out .steps
    python3 kernel/compare.py .replay/exports/Complete.ndjson --work .replay --steps .steps

For the reference proof add --hashes kernel/blocks.sha256 to the
compare.py command to compare all the block exports with the ones
checked in Section 6. The compressed file from Section 5 can take the
place of .replay/exports/Complete.ndjson. To check its digest, run

    (cd ../.. && shasum -a 256 -c verification/lean/kernel/complete.sha256)

For each joining step, the program compares the premises with the
types of the cited results. It puts those results back into the
implication and compares the resulting type and proof with the ones
in the assembled export. It also compares each block and checks that
the declarations used in the assembled proof occur in the component
exports. The comparison uses SHA-256 digests of terms, ignoring local
index numbers in the export, binder names and elaboration hints.
Bound variable indices, constant names, arguments and universe levels
are retained.

This is a check that files agree. The kernel checks the proofs.
