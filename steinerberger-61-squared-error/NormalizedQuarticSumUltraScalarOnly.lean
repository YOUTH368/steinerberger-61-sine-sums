/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticGapRational
set_option warningAsError true
noncomputable section
namespace NormalizedQuarticGap

/-- Weaker rational thresholds proposed for cheaper cubic and improved moment certificates.
This module proves only rational arithmetic and the finite conditional LP
comparison; the analytic verification of these thresholds is separate. -/
def sumUltraB2Lower : ℝ := 560/1000000
def sumUltraB3Lower : ℝ := 308/10000000
def sumUltraRawIUpper : ℝ := 12/10000
def sumUltraBeta : ℝ := 1/500000
def sumUltraMargin : ℝ := 2/1000000
def sumUltraKbar : ℝ := Bbar+4*Tbar
def sumUltraNuOutBar : ℝ := (8/3)*Obar
def sumUltraGapNumerator : ℝ := min (sumUltraBeta/2) (sumUltraMargin*(sumUltraBeta/(2*sumUltraKbar)))
def sumUltraGap : ℝ := sumUltraGapNumerator/Mbar

theorem sumUltraScalar_rational_caps :
    sumUltraRawIUpper+7*sumUltraBeta≤2*(sumUltraB2Lower+2*sumUltraB3Lower)-2*Bbar*sumUltraNuOutBar ∧
    sumUltraMargin≤min sumUltraB2Lower (2*sumUltraB3Lower)-4*Tbar-
      (2*Bbar+4*Tbar)*sumUltraNuOutBar ∧
    0<sumUltraBeta ∧ 0<sumUltraMargin ∧ 0<sumUltraKbar ∧ 0<sumUltraNuOutBar ∧ 0<sumUltraGapNumerator ∧
    0≤sumUltraB2Lower ∧ 0≤sumUltraB3Lower ∧ 1/3000000000 < sumUltraGap := by
  norm_num [sumUltraB2Lower,sumUltraB3Lower,sumUltraRawIUpper,sumUltraBeta,sumUltraMargin,sumUltraKbar,sumUltraNuOutBar,
    sumUltraGapNumerator,sumUltraGap,Bbar,Tbar,Obar,Mbar,min_def]

theorem sumUltraGap_gt : 1/3000000000 < sumUltraGap :=
  sumUltraScalar_rational_caps.2.2.2.2.2.2.2.2.2

#print axioms sumUltraScalar_rational_caps
#print axioms sumUltraGap_gt
end NormalizedQuarticGap
