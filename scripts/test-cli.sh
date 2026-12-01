#!/usr/bin/env bash
# Runs paccheck on the proofs in tests/data and on broken copies of them, and
# checks its exit codes, which are pacheck's: 0 the target is inferred (or no
# target is given and every rule checks), 1 a rule is incorrect or a file does
# not parse, 2 every rule checks but the target is not inferred.  The proof
# `exponents` is about variables that are not Boolean, and needs -e.
set -u
cd "$(dirname "$0")/.." || exit 1
lake build paccheck > /dev/null || exit 1
B=.lake/build/bin/paccheck
D=tests/data
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
failed=0

expect() {  # expect <exit code> <description> <paccheck arguments>
  local want=$1 what=$2
  shift 2
  "$B" "$@" > "$T/out" 2>&1
  local got=$?
  if [ "$got" = "$want" ]; then
    echo "ok    $what"
  else
    echo "FAIL  $what: exit code $got, expected $want"
    sed 's/^/      /' "$T/out"
    failed=1
  fi
}

for p in sp-ar-cl-4 pacheck2-example pacheck1-example; do
  expect 0 "$p" $D/$p.input $D/$p.proof $D/$p.target
  expect 0 "$p, no target" $D/$p.input $D/$p.proof
done
E=$D/exponents
expect 0 "exponents, -e" -e $E.input $E.proof $E.target
expect 0 "exponents, --use-exponents after the files" $E.input $E.proof $E.target --use-exponents
expect 0 "exponents, -e, no target" -e $E.input $E.proof

P=$D/sp-ar-cl-4
sed '1s/+1;$/+2;/' $P.proof > "$T/wrong.proof"
expect 1 "a wrong conclusion" $P.input "$T/wrong.proof" $P.target
sed 's/-s0+/-2*s0+/' $P.target > "$T/wrong.target"
expect 2 "a target that is not inferred" $P.input $P.proof "$T/wrong.target"
{ cat $P.proof; echo "1000 % 7, 0;"; } > "$T/deleted.proof"
expect 1 "citing a deleted polynomial" $P.input "$T/deleted.proof" $P.target
{ cat $P.proof; echo "1000 = v, a0*b0;"; } > "$T/extension.proof"
expect 1 "an extension rule" $P.input "$T/extension.proof" $P.target
head -c -2 $P.proof > "$T/truncated.proof"
expect 1 "a truncated proof" $P.input "$T/truncated.proof" $P.target
expect 1 "a missing file" $P.input "$T/missing.proof" $P.target

expect 1 "exponents without -e" $E.input $E.proof $E.target
expect 1 "a proof that needs Boolean variables, with -e" -e $P.input $P.proof $P.target
sed '1s/x^4-4;$/x^3-4;/' $E.proof > "$T/wrong-exponent.proof"
expect 1 "a wrong exponent" -e $E.input "$T/wrong-exponent.proof" $E.target
echo "y^4-2*y;" > "$T/wrong-exponent.target"
expect 2 "a target with a wrong exponent" -e $E.input $E.proof "$T/wrong-exponent.target"
echo "x^10001;" > "$T/large-exponent.target"
expect 1 "an exponent above the degree bound" -e $E.input $E.proof "$T/large-exponent.target"
expect 1 "an unknown option" -x $E.input $E.proof $E.target

exit $failed
