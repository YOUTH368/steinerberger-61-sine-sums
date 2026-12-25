/- SPDX-License-Identifier: MIT -/
import LargePowerEightScalarMargin
import NormalizedQuarticKRLPGAP
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
open Finset
namespace SineLargePower
open NormalizedQuarticGap SingleModeSuperquadratic Stein61

/-- A genuine finite mass-correction LP comparison at all integer powers
p=s+1≥8, conditional on the indicated per-power analytic scale bounds.
The existing max-budget transport lemma is exponent-independent and is
used directly; the cutoff and actual higher-power corrections are not
assumed to have been formally identified by this theorem. -/
theorem large_power_eight_normalized_maxLP_gap (s : ℕ) (hs : 7≤s)
    (P w₁ w₂ w₃ w₇ : ℝ)
    (hP : 0<P) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃) (hw₇ : 0≤w₇)
    (hw₃₂ : w₃≤w₂) (hw₇₃ : w₇≤(9/49)*w₃) (hw₇₂ : w₇≤(4/49)*w₂)
    (hr₁ : w₂/w₁≤216/1000) (hr₂ : w₂^2/(w₁*w₃)≤508/1000)
    (S t : Finset ℝ) (ν B D : ℝ→ℝ) (b c M I : ℝ)
    (hS : proxySpecial⊆S) (h0 : 0∈S) (ht : t⊆S) (htd : Disjoint t proxySpecial)
    (hν : ∀r∈S,0≤ν r) (hνsum : (∑ r∈S,ν r)=1)
    (hB : ∀r∈S,0≤B r) (hb : P*w₂^s/720≤b) (hc : P*w₃^s/1080≤c)
    (hM : 0<M) (hI : 0≤I)
    (hBs : B (1/2)=b ∧ B (1/3)=c ∧ B (2/3)=c)
    (hDs : D (1/2)=b ∧ D (1/3)= -c ∧ D (2/3)= -c)
    (hD : ∀r∈S, |D r|≤ B r+4*(if r∈t then B r else 0))
    (hBcap : (∑ r∈S,B r)≤(153/2000)*P*w₂^s) (hTcap : (∑ r∈t,B r)≤(6/25)*P*w₇^s)
    (hE : originMean S ν≤(11/10)*(w₂/w₁)^(s+1)) :
    (P*w₃^s/2000)/M < LPOptimal false S (proxyCoeff S ν B M) I -
      LPOptimal false S (proxyCoeff S ν D M) I := by
  have hB0 : 0≤∑ r∈S,B r := sum_nonneg hB
  have hT0 : 0≤∑ r∈t,B r := sum_nonneg (fun r hr=>hB r (ht hr))
  have hE0 : 0≤originMean S ν := sum_nonneg (fun r hr=>mul_nonneg (hν r hr) (circleGap_bounds r).1)
  have hb0 : 0≤b := (by positivity : 0≤P*w₂^s/720).trans hb
  have hc0 : 0≤c := (by positivity : 0≤P*w₃^s/1080).trans hc
  have hscalar := large_power_eight_scalar_margin s hs P w₁ w₂ w₃ w₇ b c
    (∑ r∈S,B r) (∑ r∈t,B r) (originMean S ν)
    hP hw₁ hw₂ hw₃ hw₇ hw₃₂ hw₇₃ hw₇₂ hr₁ hr₂ hb hc hB0 hT0 hE0 hBcap hTcap hE
  have hproxy := normalized_maxLP_proxy_gap S t ν B D b c M I hS h0 ht htd
    hν hνsum hB hb0 hc0 hM hI hBs hDs hD
  exact (div_lt_div_of_pos_right hscalar hM).trans_le hproxy

#print axioms large_power_eight_normalized_maxLP_gap
end SineLargePower
