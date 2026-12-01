#!/usr/bin/env bash
# Runs paccheck on the proofs in tests/data and on broken copies of them, and
# checks its exit codes, which are pacheck's: 0 the target is inferred (or no
# target is given and every rule checks), 1 a rule is incorrect or a file does
# not parse, 2 every rule checks but the target is not inferred.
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

for p in sp-ar-cl-4 pacheck2-example; do
  expect 0 "$p" $D/$p.input $D/$p.proof $D/$p.target
  expect 0 "$p, no target" $D/$p.input $D/$p.proof
done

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

exit $failed
