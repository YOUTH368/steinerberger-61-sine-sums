/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
import NormalizedQuarticHornerPrefixPoint
set_option warningAsError true
namespace NormalizedQuarticGap

theorem kernelCorrectionHorner_eq (n d : ℤ) : kernelCorrectionHorner n d = fixedCorrectionHorner n d := rfl

theorem kernelLogUnitHorner_eq (n d : ℤ) : kernelLogUnitHorner n d = fixedLogUnitHorner n d := rfl

theorem kernelLogDyadicHorner_eq (n d j : ℤ) : kernelLogDyadicHorner n d j = fixedLogDyadicHorner n d j := by
  simp only [kernelLogDyadicHorner,fixedLogDyadicHorner,kernelLogUnitHorner_eq,kernelHornerD,fixedLogD]

theorem kernelScalarNearHorner_eq (n d un ud j : ℤ) : kernelScalarNearHorner n d un ud j = fixedScalarNearHorner n d un ud j := by
  simp only [kernelScalarNearHorner,fixedScalarNearHorner,kernelCorrectionHorner_eq,kernelLogDyadicHorner_eq,kernelHornerGamma,fixedGamma]

theorem kernelScalarFar_eq (n d : ℤ) : kernelScalarFar n d = fixedScalarFar n d := rfl

theorem kernelModeScalarHorner_eq (m j : ℕ) : kernelModeScalarHorner m j = fixedModeScalarHorner m j := by
  simp only [kernelModeScalarHorner,fixedModeScalarHorner,kernelScalarNearHorner_eq,kernelScalarFar_eq]

theorem kernelHornerSum_eq (f : ℕ → FixedEnclosure) (n : ℕ) : kernelHornerSum f n = FixedEnclosure.sum f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [kernelHornerSum,FixedEnclosure.sum,ih]

theorem kernelOriginPrefixHorner_eq (j i N : ℕ) : kernelOriginPrefixHorner j i N = fixedOriginPrefixHorner j i N := by
  simp only [kernelOriginPrefixHorner,kernelHornerSum_eq,kernelModeScalarHorner_eq,fixedOriginPrefixHorner,kernelHornerD,fixedLogD]

theorem kernelActualOriginHorner_eq (j i N : ℕ) : kernelActualOriginHorner j i N = fixedActualOriginHorner j i N := by
  simp only [kernelActualOriginHorner,fixedActualOriginHorner,kernelOriginPrefixHorner_eq,kernelOriginTailRadius,fixedOriginTailRadius,kernelHornerD,fixedLogD]

theorem kernelCoarsePointHornerOK_eq (j i : ℕ) : kernelCoarsePointHornerOK j i = coarsePointHornerOK j i := by
  simp only [kernelCoarsePointHornerOK,coarsePointHornerOK,kernelActualOriginHorner_eq]

theorem kernelCoarsePointHorner_bound_real (j i : ℕ) (hc : kernelCoarsePointHornerOK j i) :
    |originProfile (actualMeshX j (16*i))| ≤ (coarsePointCap j i:ℝ)/1000000 := by
  rw [kernelCoarsePointHornerOK_eq] at hc
  exact coarsePointHorner_bound_real j i hc

#print axioms kernelCoarsePointHorner_bound_real
end NormalizedQuarticGap
