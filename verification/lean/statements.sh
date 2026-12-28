#!/bin/sh
# Print the statements Lean sees. With a proof directory, import the final
# theorem as well. Check its type independently of its axiom report.
# Imported proofs are read from the build.
set -eu
cd "$(dirname "$0")"
if [ "$#" = 0 ]; then
    module=Pessimal
elif [ "$#" = 1 ] && [ -s "$1/Complete.olean" ]; then
    module=Complete
else
    echo 'Usage: sh statements.sh [PROOF_DIRECTORY]' >&2
    exit 2
fi
search="$(lake env printenv LEAN_PATH)"
if [ "$module" = Complete ]; then
    search="$search:$(cd "$1" && pwd)"
fi
export LEAN_PATH="$search"
export LEAN_ABORT_ON_PANIC=1
{
    printf 'module\npublic import %s\n' "$module"
    cat <<'LEAN'
open Pessimal.Manuscript
#print body
#print packing
#print share
#print upperDensity
#print periodic
#print copies
#print double
#print δ
#print δDL
#print unitHeptagon
#print heptagon
#print displayedPacking
#print ρ
#print regularHeptagon
#print universalBound
#print localCorollary
#print densityInterval
#check value
#check theorem_one
#check theorem_one_by_windows
#check corollary
#check theorem_two_of_finite_lemma
#print Pessimal.Cert.ClosedCoverage
#print Pessimal.Cert.Verified
#print axioms theorem_one
#print axioms theorem_one_by_windows
#print axioms corollary
LEAN
    if [ "$module" = Complete ]; then
        cat <<'LEAN'
#check Pessimal.Cert.verified
#check Pessimal.Certified.finite_coverage
#check Pessimal.Certified.theorem_two
#check Pessimal.Certified.interval
#check Pessimal.Certified.paper
example : Pessimal.Cert.Verified := Pessimal.Cert.verified
example : regularHeptagon ∧ universalBound ∧ localCorollary ∧ densityInterval :=
  Pessimal.Certified.paper
#print axioms Pessimal.Cert.verified
#print axioms Pessimal.Certified.paper
LEAN
    fi
} | lean -j1 -s131072 -DwarningAsError=true --stdin
