#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
base="${SINE61_BASE_DIR:-../steinerberger-61-cusp}"
cat "$base/AlmostEverywhere.lean" "$base/LpRates.leanpart" > "$d/Base.leanfrag"
printf '%s  %s\n' 3924c966d064796de80d4a0b0d928ee41cf636501d9d54bebdfe1834d28d770e "$d/Base.leanfrag" | sha256sum -c -
cp ./*.lean "$d/"
lp="${LEAN_DEP_PATH:-$(lake env printenv LEAN_PATH)}"
lean_bin="${LEAN_BIN:-$(lake env which lean)}"
run() {
  LEAN_PATH="$d:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$d" "$@"
}
for m in ReciprocalSquareTail FrequencyMatch CosineTailFinite CosineTailL2 CosineTailMixed CosineTailAE WeightedSquareTail; do
  run -o "$d/$m.olean" "$d/$m.lean"
done
{
  printf '%s\n' 'import Mathlib.Analysis.Normed.Ring.InfiniteSum' 'import Mathlib.Algebra.Order.Floor.Semifield' 'import CosineTailMixed' 'import Mathlib.MeasureTheory.Function.ConvergenceInMeasure'
  cat "$d/Base.leanfrag"
  printf '\n'
  sed -n '/^set_option/,$p' CosineTailAE.lean
  cat CenteredBridge.leanpart
  sed -n '/^set_option/,$p' WeightedSquareTail.lean
  cat CenteredSquareFinite.leanpart
} > "$d/CenteredSquareJoined.lean"
printf '%s  %s\n' eefc3f852f0718a3d2794caef7937d345c971baf9000fbe725a8cae9d6cdd0cf "$d/CenteredSquareJoined.lean" | sha256sum -c -
run "$d/CenteredSquareJoined.lean"
cp "$d/CenteredSquareJoined.lean" "$d/FinalJoined.lean"
run -o "$d/FinalJoined.olean" "$d/FinalJoined.lean"
run "$d/Nonres.lean"

run "$d/SquareRational.lean"

run -o "$d/CosineTailShifted.olean" "$d/CosineTailShifted.lean"
run -o "$d/WaveMulCLM.olean" "$d/WaveMulCLM.lean"
run "$d/ShiftedTailInfinite.lean"
run "$d/ShiftedGridArithmetic.lean"
run "$d/ReciprocalMidpoint.lean"
