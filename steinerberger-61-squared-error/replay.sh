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

run -o "$d/SquareRational.olean" "$d/SquareRational.lean"

run -o "$d/CosineTailShifted.olean" "$d/CosineTailShifted.lean"
run -o "$d/WaveMulCLM.olean" "$d/WaveMulCLM.lean"
run -o "$d/ShiftedTailInfinite.olean" "$d/ShiftedTailInfinite.lean"
run -o "$d/ShiftedGridArithmetic.olean" "$d/ShiftedGridArithmetic.lean"
run -o "$d/ReciprocalMidpoint.olean" "$d/ReciprocalMidpoint.lean"
run "$d/WeightedMidpoint.lean"
run -o "$d/ShiftGridBounds.olean" "$d/ShiftGridBounds.lean"
{
  printf '%s\n' 'import ReciprocalMidpoint'
  cat "$d/FinalJoined.lean"
  sed -n '/^set_option/,$p' WeightedMidpoint.lean
  cat CenteredSecond.leanpart
} > "$d/CenteredSecondJoined.lean"
printf '%s  %s\n' 41744f23dbd8eafe69021b84a7e65e93031f4aad6b8a3c7e17f61e303958375e "$d/CenteredSecondJoined.lean" | sha256sum -c -
run -o "$d/CenteredSecondJoined.olean" "$d/CenteredSecondJoined.lean"
run -o "$d/Oscillation.olean" "$d/Oscillation.lean"
run -o "$d/ActualOscillation.olean" "$d/ActualOscillation.lean"
run -o "$d/ShiftedPairSum.olean" "$d/ShiftedPairSum.lean"
run -o "$d/MinSum.olean" "$d/MinSum.lean"
run -o "$d/ShiftedPairCombined.olean" "$d/ShiftedPairCombined.lean"
run -o "$d/OscillationExtrema.olean" "$d/OscillationExtrema.lean"
run -o "$d/SquareGridTarget.olean" "$d/SquareGridTarget.lean"
run -o "$d/ShiftedCovarianceWrapper.olean" "$d/ShiftedCovarianceWrapper.lean"
run -o "$d/ActualFourierError.olean" "$d/ActualFourierError.lean"
run "$d/ExactRemainder.lean"
run "$d/ActualOscillationExtrema.lean"
run -o "$d/SquareGridMeasure.olean" "$d/SquareGridMeasure.lean"
run -o "$d/ActualSineReflection.olean" "$d/ActualSineReflection.lean"
run -o "$d/SquareGridSine.olean" "$d/SquareGridSine.lean"
run -o "$d/ActualFourierAll.olean" "$d/ActualFourierAll.lean"
run -o "$d/ActualSquareMeasure.olean" "$d/ActualSquareMeasure.lean"
run -o "$d/SquareCircleTest.olean" "$d/SquareCircleTest.lean"
run -o "$d/ActualSquareWeak.olean" "$d/ActualSquareWeak.lean"
run -o "$d/SquareGridAtomBridge.olean" "$d/SquareGridAtomBridge.lean"
run -o "$d/ActualSquareQuantitative.olean" "$d/ActualSquareQuantitative.lean"
run -o "$d/ActualSquareC2.olean" "$d/ActualSquareC2.lean"
run -o "$d/OscillationPeriodic.olean" "$d/OscillationPeriodic.lean"
run -o "$d/GeneralLpTail.olean" "$d/GeneralLpTail.lean"
run -o "$d/GeneralPDenominator.olean" "$d/GeneralPDenominator.lean"
run -o "$d/OscillationMean.olean" "$d/OscillationMean.lean"
run -o "$d/ReciprocalThird.olean" "$d/ReciprocalThird.lean"
run -o "$d/GeneralLpKernel.olean" "$d/GeneralLpKernel.lean"
run -o "$d/ActualThirdOrder.olean" "$d/ActualThirdOrder.lean"
run -o "$d/GeneralLpLocalProfile.olean" "$d/GeneralLpLocalProfile.lean"
run -o "$d/GeneralLpEnvelope.olean" "$d/GeneralLpEnvelope.lean"
run -o "$d/GeneralPKernelProfile.olean" "$d/GeneralPKernelProfile.lean"
run -o "$d/TruncatedMinSum.olean" "$d/TruncatedMinSum.lean"
run -o "$d/ThirdOscillationExtrema.olean" "$d/ThirdOscillationExtrema.lean"
run -o "$d/GeneralPKernelTail.olean" "$d/GeneralPKernelTail.lean"
run -o "$d/ActualThirdQuantitative.olean" "$d/ActualThirdQuantitative.lean"
run -o "$d/GeneralLpWindow.olean" "$d/GeneralLpWindow.lean"
run -o "$d/GeneralLpWindowSeparation.olean" "$d/GeneralLpWindowSeparation.lean"
run -o "$d/GeneralLpPartition.olean" "$d/GeneralLpPartition.lean"
run -o "$d/ActualPDenominatorPlus.olean" "$d/ActualPDenominatorPlus.lean"
run -o "$d/GeneralPDensityComparison.olean" "$d/GeneralPDensityComparison.lean"
run -o "$d/GeneralPKernelTailPlus.olean" "$d/GeneralPKernelTailPlus.lean"
run -o "$d/GeneralLpGeometry.olean" "$d/GeneralLpGeometry.lean"
run -o "$d/GeneralLpPrefixIntegrable.olean" "$d/GeneralLpPrefixIntegrable.lean"
run -o "$d/GeneralLpCycle.olean" "$d/GeneralLpCycle.lean"
run -o "$d/ActualPDensityTransfer.olean" "$d/ActualPDensityTransfer.lean"
run -o "$d/ActualPCenterMass.olean" "$d/ActualPCenterMass.lean"
run -o "$d/ActualPRationalMass.olean" "$d/ActualPRationalMass.lean"
run -o "$d/GeneralLpRatCount.olean" "$d/GeneralLpRatCount.lean"
run -o "$d/ActualPCenterBound.olean" "$d/ActualPCenterBound.lean"
run -o "$d/ActualPResonanceMass.olean" "$d/ActualPResonanceMass.lean"
run -o "$d/GeneralLpRatBridge.olean" "$d/GeneralLpRatBridge.lean"
run -o "$d/ActualPUniformLimit.olean" "$d/ActualPUniformLimit.lean"
run -o "$d/GeneralLpAtomLimit.olean" "$d/GeneralLpAtomLimit.lean"
run -o "$d/ActualGeneralPWeak.olean" "$d/ActualGeneralPWeak.lean"
run -o "$d/TotientPowerTailBase.olean" "$d/TotientPowerTailBase.lean"
run -o "$d/TotientPowerConvolution.olean" "$d/TotientPowerConvolution.lean"
run -o "$d/TotientPowerAsymptotic.olean" "$d/TotientPowerAsymptotic.lean"
run -o "$d/ActualPSharpTail.olean" "$d/ActualPSharpTail.lean"
run -o "$d/ActualPRationalTailCount.olean" "$d/ActualPRationalTailCount.lean"
run -o "$d/GeneralLpKernelRate.olean" "$d/GeneralLpKernelRate.lean"
run -o "$d/GeneralLpUniformEnvelope.olean" "$d/GeneralLpUniformEnvelope.lean"
run -o "$d/TotientPowerErrorPointwise.olean" "$d/TotientPowerErrorPointwise.lean"
run -o "$d/ActualPRationalTailErrorCombined.olean" "$d/ActualPRationalTailErrorCombined.lean"
run -o "$d/GeneralLpPrefixRate.olean" "$d/GeneralLpPrefixRate.lean"
run -o "$d/GeneralLpEnvelopeIntegrals.olean" "$d/GeneralLpEnvelopeIntegrals.lean"
run -o "$d/GeneralLpQuantGeometry.olean" "$d/GeneralLpQuantGeometry.lean"
run -o "$d/GeneralLpIntegralBound.olean" "$d/GeneralLpIntegralBound.lean"
run -o "$d/GeneralLpLocalIntegralRate.olean" "$d/GeneralLpLocalIntegralRate.lean"
run -o "$d/GeneralLpCutoffArithmetic.olean" "$d/GeneralLpCutoffArithmetic.lean"
run -o "$d/GeneralLpCutoffAlgebra.olean" "$d/GeneralLpCutoffAlgebra.lean"
run -o "$d/GeneralLpLipschitzRate.olean" "$d/GeneralLpLipschitzRate.lean"
run -o "$d/AtomMassMonotone.olean" "$d/AtomMassMonotone.lean"
run -o "$d/AtomThresholdExactCutoff.olean" "$d/AtomThresholdExactCutoff.lean"
run -o "$d/P2AtomMassGlobalMonotone.olean" "$d/P2AtomMassGlobalMonotone.lean"
run -o "$d/P2LipschitzEnergyBoxParseval.olean" "$d/P2LipschitzEnergyBoxParseval.lean"
run -o "$d/P2SharpLipschitzRate.olean" "$d/P2SharpLipschitzRate.lean"
