/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticSumProxyFinal
set_option warningAsError true
noncomputable section
open Finset Set Filter MeasureTheory
namespace NormalizedQuarticGap
open SingleModeSuperquadratic Stein61

/-- Weaker rational thresholds proposed for cheaper cubic and improved moment certificates.
This module proves only rational arithmetic and the finite conditional LP
comparison; the analytic verification of these thresholds is separate. -/
def sumWeakB2Lower : ℝ := 59/100000
def sumWeakB3Lower : ℝ := 33/1000000
def sumWeakRawIUpper : ℝ := 12/10000
def sumWeakBeta : ℝ := 1/100000
def sumWeakMargin : ℝ := 7/1000000
def sumWeakKbar : ℝ := Bbar+4*Tbar
def sumWeakNuOutBar : ℝ := (8/3)*Obar
def sumWeakGapNumerator : ℝ := min (sumWeakBeta/2) (sumWeakMargin*(sumWeakBeta/(2*sumWeakKbar)))
def sumWeakGap : ℝ := sumWeakGapNumerator/Mbar

theorem sumWeakScalar_rational_caps :
    sumWeakRawIUpper+7*sumWeakBeta≤2*(sumWeakB2Lower+2*sumWeakB3Lower)-2*Bbar*sumWeakNuOutBar ∧
    sumWeakMargin≤min sumWeakB2Lower (2*sumWeakB3Lower)-4*Tbar-
      (2*Bbar+4*Tbar)*sumWeakNuOutBar ∧
    0<sumWeakBeta ∧ 0<sumWeakMargin ∧ 0<sumWeakKbar ∧ 0<sumWeakNuOutBar ∧ 0<sumWeakGapNumerator ∧
    0≤sumWeakB2Lower ∧ 0≤sumWeakB3Lower ∧ 1/200000000 < sumWeakGap := by
  norm_num [sumWeakB2Lower,sumWeakB3Lower,sumWeakRawIUpper,sumWeakBeta,sumWeakMargin,sumWeakKbar,sumWeakNuOutBar,
    sumWeakGapNumerator,sumWeakGap,Bbar,Tbar,Obar,Mbar,min_def]

theorem sumWeakGap_gt : 1/200000000 < sumWeakGap :=
  sumWeakScalar_rational_caps.2.2.2.2.2.2.2.2.2

theorem normalized_sum_proxy_gap_of_weakScalarBounds
    (s t : Finset ℝ) (ν B D : ℝ→ℝ) (b c M I : ℝ)
    (hs : proxySpecial⊆s) (h0 : 0∈s) (ht : t⊆s) (htd : Disjoint t proxySpecial)
    (hν : ∀r∈s,0≤ν r) (hνsum : (∑ r∈s,ν r)=1)
    (hB : ∀r∈s,0≤B r) (hb : sumWeakB2Lower≤b) (hc : sumWeakB3Lower≤c)
    (hM : 0<M) (hMbar : M≤Mbar) (hI : 0≤I) (hIcap : I≤sumWeakRawIUpper)
    (hBs : B (1/2)=b ∧ B (1/3)=c ∧ B (2/3)=c)
    (hDs : D (1/2)=b ∧ D (1/3)= -c ∧ D (2/3)= -c)
    (hD : ∀r∈s, |D r|≤ B r+4*(if r∈t then B r else 0))
    (hBbar : (∑ r∈s,B r)≤Bbar) (hTbar : (∑ r∈t,B r)≤Tbar)
    (hνout : 1-ν 0≤sumWeakNuOutBar) :
    sumWeakGap ≤ LPOptimal true s (proxyCoeff s ν B M) (I/M) -
      LPOptimal true s (proxyCoeff s ν D M) (I/M) := by
  let A := ∑ r∈s,B r
  let T := ∑ r∈t,B r
  let e := 1-ν 0
  have hA : 0≤A := sum_nonneg hB
  have hT : 0≤T := sum_nonneg (fun r hr=>hB r (ht hr))
  have he : 0≤e := by
    have hh := Finset.single_le_sum hν h0
    rw [hνsum] at hh
    unfold e
    linarith
  obtain ⟨hboost0,hmargin0,hβ,hm,hK,hE,hnum,hb0,hc0,_⟩ := sumWeakScalar_rational_caps
  have hbe : A*e≤Bbar*sumWeakNuOutBar :=
    mul_le_mul hBbar hνout he (hA.trans hBbar)
  have hboost : I+7*sumWeakBeta≤2*(b+2*c)-2*A*e := by
    linarith
  have hte : (2*A+4*T)*e≤(2*Bbar+4*Tbar)*sumWeakNuOutBar := by
    apply mul_le_mul _ hνout he _
    · linarith
    · linarith
  have hmargin : sumWeakMargin≤min b (2*c)-4*T-(2*A+4*T)*e := by
    have hmin := min_le_min hb (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤2))
    linarith
  have hKcap : A+4*T≤sumWeakKbar := by
    unfold sumWeakKbar
    linarith
  have h := normalized_sumLP_proxy_gap s t ν B D b c M I sumWeakBeta sumWeakKbar sumWeakMargin hs h0 ht htd
    hν hνsum hB (hb0.trans hb) (hc0.trans hc) hM hI hBs hDs hD hβ hK hm hboost hKcap hmargin
  exact (div_le_div_of_nonneg_left hnum.le hM hMbar).trans h

#print axioms sumWeakScalar_rational_caps
#print axioms sumWeakGap_gt
#print axioms normalized_sum_proxy_gap_of_weakScalarBounds
end NormalizedQuarticGap
