/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticSumProxyFinal
set_option warningAsError true
noncomputable section
open Finset Set Filter MeasureTheory
namespace NormalizedQuarticGap
open SingleModeSuperquadratic Stein61

/-- Conservative rational thresholds from the stronger paper certificates.
This module proves only rational arithmetic and the finite conditional LP
comparison; the analytic verification of these thresholds is separate. -/
def sumB2Lower : ℝ := 717/1000000
def sumB3Lower : ℝ := 406/10000000
def sumRawIUpper : ℝ := 13/10000
def sumBeta : ℝ := 1/35000
def sumMargin : ℝ := 1/50000
def sumKbar : ℝ := Bbar+4*Tbar
def sumNuOutBar : ℝ := (8/3)*Obar
def sumGapNumerator : ℝ := min (sumBeta/2) (sumMargin*(sumBeta/(2*sumKbar)))
def sumGap : ℝ := sumGapNumerator/Mbar

theorem sumScalar_rational_caps :
    sumRawIUpper+7*sumBeta≤2*(sumB2Lower+2*sumB3Lower)-2*Bbar*sumNuOutBar ∧
    sumMargin≤min sumB2Lower (2*sumB3Lower)-4*Tbar-
      (2*Bbar+4*Tbar)*sumNuOutBar ∧
    0<sumBeta ∧ 0<sumMargin ∧ 0<sumKbar ∧ 0<sumNuOutBar ∧ 0<sumGapNumerator ∧
    0≤sumB2Lower ∧ 0≤sumB3Lower ∧ 1/20000000 < sumGap := by
  norm_num [sumB2Lower,sumB3Lower,sumRawIUpper,sumBeta,sumMargin,sumKbar,sumNuOutBar,
    sumGapNumerator,sumGap,Bbar,Tbar,Obar,Mbar,min_def]

theorem sumGap_gt : 1/20000000 < sumGap :=
  sumScalar_rational_caps.2.2.2.2.2.2.2.2.2

theorem normalized_sum_proxy_gap_of_scalarBounds
    (s t : Finset ℝ) (ν B D : ℝ→ℝ) (b c M I : ℝ)
    (hs : proxySpecial⊆s) (h0 : 0∈s) (ht : t⊆s) (htd : Disjoint t proxySpecial)
    (hν : ∀r∈s,0≤ν r) (hνsum : (∑ r∈s,ν r)=1)
    (hB : ∀r∈s,0≤B r) (hb : sumB2Lower≤b) (hc : sumB3Lower≤c)
    (hM : 0<M) (hMbar : M≤Mbar) (hI : 0≤I) (hIcap : I≤sumRawIUpper)
    (hBs : B (1/2)=b ∧ B (1/3)=c ∧ B (2/3)=c)
    (hDs : D (1/2)=b ∧ D (1/3)= -c ∧ D (2/3)= -c)
    (hD : ∀r∈s, |D r|≤ B r+4*(if r∈t then B r else 0))
    (hBbar : (∑ r∈s,B r)≤Bbar) (hTbar : (∑ r∈t,B r)≤Tbar)
    (hνout : 1-ν 0≤sumNuOutBar) :
    sumGap ≤ LPOptimal true s (proxyCoeff s ν B M) (I/M) -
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
  obtain ⟨hboost0,hmargin0,hβ,hm,hK,hE,hnum,hb0,hc0,_⟩ := sumScalar_rational_caps
  have hbe : A*e≤Bbar*sumNuOutBar :=
    mul_le_mul hBbar hνout he (hA.trans hBbar)
  have hboost : I+7*sumBeta≤2*(b+2*c)-2*A*e := by
    linarith
  have hte : (2*A+4*T)*e≤(2*Bbar+4*Tbar)*sumNuOutBar := by
    apply mul_le_mul _ hνout he _
    · linarith
    · linarith
  have hmargin : sumMargin≤min b (2*c)-4*T-(2*A+4*T)*e := by
    have hmin := min_le_min hb (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤2))
    linarith
  have hKcap : A+4*T≤sumKbar := by
    unfold sumKbar
    linarith
  have h := normalized_sumLP_proxy_gap s t ν B D b c M I sumBeta sumKbar sumMargin hs h0 ht htd
    hν hνsum hB (hb0.trans hb) (hc0.trans hc) hM hI hBs hDs hD hβ hK hm hboost hKcap hmargin
  exact (div_le_div_of_nonneg_left hnum.le hM hMbar).trans h

#print axioms sumScalar_rational_caps
#print axioms sumGap_gt
#print axioms normalized_sum_proxy_gap_of_scalarBounds
end NormalizedQuarticGap
