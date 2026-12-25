/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticKRLPGAP
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
namespace NormalizedQuarticGap
open SingleModeSuperquadratic Stein61

/-- An arbitrary nonnegative excess majorant replaces the older special
four-times-tail majorant. It vanishes at the special transport points. -/
theorem proxy_origin_upper_excess (s : Finset ℝ) (B D X v : ℝ→ℝ) (b c:ℝ)
    (hs:proxySpecial⊆s) (hB:∀r∈s,0≤B r) (hX:∀r∈s,0≤X r)
    (hb:0≤b) (hc:0≤c)
    (hD:∀r∈s,|D r|≤B r+X r)
    (hDs:D (1/2)=b ∧ D (1/3)= -c ∧ D (2/3)= -c)
    (hv:∀r∈s,|v r-v 0|≤circleGap r)
    (hxy:|v (1/2)-v (1/3)|≤1/6) (hxz:|v (1/2)-v (2/3)|≤1/6) :
    |proxyOrigin s D v|≤proxyCost b c+(∑r∈s\proxySpecial,B r*circleGap r)+(∑r∈s,X r)/2 := by
  let u:=s\proxySpecial
  have hu:u⊆s := sdiff_subset
  have hsplit : proxyOrigin s D v =
      (∑r∈proxySpecial,D r*(v r-v 0))+(∑r∈u,D r*(v r-v 0)) := by
    unfold proxyOrigin u
    exact (Finset.sum_sdiff hs).symm.trans (add_comm _ _)
  have hsp : |∑r∈proxySpecial,D r*(v r-v 0)|≤proxyCost b c := by
    rw [proxySpecial_sum,hDs.1,hDs.2.1,hDs.2.2]
    have hh := proxySpecial_values
    have h1 := hv (1/2) (hs (by norm_num [proxySpecial]))
    have h2 := hv (1/3) (hs (by norm_num [proxySpecial]))
    have h3 := hv (2/3) (hs (by norm_num [proxySpecial]))
    rw [hh.1] at h1
    rw [hh.2.1] at h2
    rw [hh.2.2.1] at h3
    have hxy' : |(v (1/2)-v 0)-(v (1/3)-v 0)|≤1/6 := by simpa only [sub_sub_sub_cancel_right] using hxy
    have hxz' : |(v (1/2)-v 0)-(v (2/3)-v 0)|≤1/6 := by simpa only [sub_sub_sub_cancel_right] using hxz
    have h := proxy_test_abs b c _ _ _ hb hc h1 h2 h3 hxy' hxz'
    convert h using 1
    ring_nf
  have hupp : |∑r∈u,D r*(v r-v 0)|≤(∑r∈u,B r*circleGap r)+(∑r∈s,X r)/2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hmono : (∑r∈u,|D r*(v r-v 0)|)≤ ∑r∈u,(B r*circleGap r+X r/2) := by
      apply sum_le_sum
      intro r hr
      have hG := circleGap_bounds r
      have hbr := hB r (hu hr)
      have hxr := hX r (hu hr)
      rw [abs_mul]
      have hh := mul_le_mul (hD r (hu hr)) (hv r (hu hr)) (abs_nonneg _) (add_nonneg hbr hxr)
      nlinarith only [hh,mul_le_mul_of_nonneg_left hG.2 hxr]
    rw [Finset.sum_add_distrib,←Finset.sum_div] at hmono
    apply hmono.trans
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg hu (f:=X) (fun r hr _=>hX r hr)) (by norm_num : (0:ℝ)≤2))
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

theorem normalized_maxLP_proxy_gap_excess (s:Finset ℝ) (ν B D X : ℝ→ℝ) (b c M I:ℝ)
    (hs:proxySpecial⊆s) (h0:0∈s)
    (hν:∀r∈s,0≤ν r) (hνsum:(∑r∈s,ν r)=1)
    (hB:∀r∈s,0≤B r) (hX:∀r∈s,0≤X r)
    (hb:0≤b) (hc:0≤c) (hM:0<M) (hI:0≤I)
    (hBs:B (1/2)=b ∧ B (1/3)=c ∧ B (2/3)=c)
    (hDs:D (1/2)=b ∧ D (1/3)= -c ∧ D (2/3)= -c)
    (hD:∀r∈s,|D r|≤B r+X r) :
    (min (4*c/3) (2*b/3)-(∑r∈s,X r)/2-
      (2*(∑r∈s,B r)+(∑r∈s,X r))*originMean s ν)/M≤
      LPOptimal false s (proxyCoeff s ν B M) I-LPOptimal false s (proxyCoeff s ν D M) I := by
  let u:=s\proxySpecial
  let e:=originMean s ν
  let A:=∑r∈s,B r
  let Y:=∑r∈s,X r
  let R:=∑r∈u,B r*circleGap r
  have he : 0≤e := sum_nonneg (fun r hr=>mul_nonneg (hν r hr) (circleGap_bounds r).1)
  have hl := proxyCoeff_lower s ν B M I
  have hsplit : (∑r∈s,B r*circleGap r)=b/2+2*c/3+R := by
    unfold R u
    rw [←Finset.sum_sdiff hs,add_comm,proxySpecial_sum]
    have hv:=proxySpecial_values
    rw [hBs.1,hBs.2.1,hBs.2.2,hv.1,hv.2.1,hv.2.2.1]
    ring
  rw [hsplit] at hl
  change (b/2+2*c/3+R)/M-A*e/M+I≤_ at hl
  have hupp : LPOptimal false s (proxyCoeff s ν D M) I≤
      (proxyCost b c+R+Y/2+(A+Y)*e)/M+I := by
    unfold LPOptimal
    apply csSup_le (LPValues_nonempty _ _ _ _)
    rintro a ⟨G,L,v,⟨⟨_,hL0,_,hL1,_⟩,_,hsep⟩,rfl⟩
    have hv : ∀r∈s,|v r-v 0|≤circleGap r := by
      intro r hr
      have hh:=hsep r hr 0 h0
      rw [sub_zero] at hh
      exact hh.trans (mul_le_of_le_one_left (circleGap_bounds r).1 hL1)
    have hm2 : (1/2:ℝ)∈s := hs (by norm_num [proxySpecial])
    have hm3 : (1/3:ℝ)∈s := hs (by norm_num [proxySpecial])
    have hm4 : (2/3:ℝ)∈s := hs (by norm_num [proxySpecial])
    have hxy := (hsep _ hm2 _ hm3).trans (mul_le_of_le_one_left (circleGap_bounds _).1 hL1)
    have hxz := (hsep _ hm2 _ hm4).trans (mul_le_of_le_one_left (circleGap_bounds _).1 hL1)
    rw [proxySpecial_values.2.2.2.1] at hxy
    rw [proxySpecial_values.2.2.2.2] at hxz
    have h1 := proxy_origin_upper_excess s B D X v b c hs hB hX hb hc hD hDs hv hxy hxz
    have h2 := proxyCenter_upper s ν D v hν hνsum hv
    have h3 : (∑r∈s,|D r|)≤A+Y := (sum_le_sum hD).trans_eq (by rw [Finset.sum_add_distrib])
    have h4 := mul_le_mul_of_nonneg_right h3 he
    have hh : -proxyCentered s ν D v≤proxyCost b c+R+Y/2+(A+Y)*e := by
      refine (neg_le_abs _).trans ?_
      change |proxyOrigin s D v|+(∑r∈s,|D r|)*e ≥ _ at h2
      change (∑r∈s,|D r|)*e≤(A+Y)*e at h4
      linarith
    rw [proxyCoeff_objective]
    exact add_le_add (div_le_div_of_nonneg_right hh hM.le) (mul_le_of_le_one_left hI hL1)
  have hsave := proxySaving b c
  have hh : (min (4*c/3) (2*b/3)-Y/2-(2*A+Y)*e)/M =
      ((b/2+2*c/3+R)/M-A*e/M+I) - ((proxyCost b c+R+Y/2+(A+Y)*e)/M+I) := by
    rw [←hsave]
    ring
  change _/M≤_
  rw [hh]
  linarith

#print axioms proxy_origin_upper_excess
#print axioms normalized_maxLP_proxy_gap_excess
end NormalizedQuarticGap
