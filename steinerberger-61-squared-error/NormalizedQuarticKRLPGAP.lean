/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticKRProxy
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
namespace NormalizedQuarticGap
open SingleModeSuperquadratic Stein61

def proxySpecial : Finset ℝ := {1/2,1/3,2/3}

theorem proxySpecial_sum (f : ℝ→ℝ) :
    (∑ r∈proxySpecial,f r)=f (1/2)+f (1/3)+f (2/3) := by
  unfold proxySpecial
  rw [Finset.sum_insert (by norm_num : (1/2:ℝ)∉({1/3,2/3}:Finset ℝ)),
    Finset.sum_insert (by norm_num : (1/3:ℝ)∉({2/3}:Finset ℝ)),Finset.sum_singleton]
  ring

theorem proxySpecial_values :
    circleGap (1/2:ℝ)=1/2 ∧ circleGap (1/3:ℝ)=1/3 ∧ circleGap (2/3:ℝ)=1/3 ∧
      circleGap ((1/2:ℝ)-1/3)=1/6 ∧ circleGap ((1/2:ℝ)-2/3)=1/6 := by
  have h1 := gap_abs_half (1/2:ℝ) (by norm_num)
  have h2 := gap_abs_half (1/3:ℝ) (by norm_num)
  have h3 := gap_abs_half (-1/3:ℝ) (by norm_num)
  have h4 := gap_abs_half ((1/2:ℝ)-1/3) (by norm_num)
  have h5 := gap_abs_half ((1/2:ℝ)-2/3) (by norm_num)
  rw [show (2/3:ℝ)=(-1/3)+1 by ring,circleGap_periodic]
  norm_num at *
  exact ⟨h1,h2,h3,h4,h5⟩

def proxyCoeff (s : Finset ℝ) (ν D : ℝ→ℝ) (M r : ℝ) : ℝ :=
  -(D r-(∑ t∈s,D t)*ν r)/M

theorem proxyCoeff_objective (s : Finset ℝ) (ν D v : ℝ→ℝ) (M I L : ℝ) :
    rootObjective s (proxyCoeff s ν D M) I v L = -proxyCentered s ν D v/M+L*I := by
  unfold rootObjective proxyCoeff proxyCentered
  congr 1
  calc
    _ = -(∑ r∈s,(D r-(∑ t∈s,D t)*ν r)*v r)/M := by
      rw [neg_div,Finset.sum_div,←Finset.sum_neg_distrib]
      apply sum_congr rfl
      intro r _
      ring
    _ = _ := by
      congr 2
      simp_rw [sub_mul,mul_sub]
      rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.sum_mul]
      congr 1
      simp_rw [mul_assoc]
      rw [←Finset.mul_sum]

theorem proxyCoeff_lower (s : Finset ℝ) (ν B : ℝ→ℝ) (M I : ℝ) :
    (∑ r∈s,B r*circleGap r)/M-(∑ r∈s,B r)*originMean s ν/M+I
      ≤LPOptimal false s (proxyCoeff s ν B M) I := by
  unfold LPOptimal
  apply le_csSup (LPValues_bdd false _ _ _)
  refine ⟨1,1,fun x=>-circleGap x,⟨by norm_num [BLBudget],?_,?_⟩,?_⟩
  · intro r _
    rw [abs_neg,abs_of_nonneg (circleGap_bounds r).1]
    linarith [(circleGap_bounds r).2]
  · intro r _ t _
    have h := periodic_lip_circle circleGap circleGap_periodic 1
      (fun x y=>by simpa using circleGap_lipschitz x y) r t
    rw [neg_sub_neg,abs_sub_comm]
    exact h
  · rw [proxyCoeff_objective,one_mul]
    have h : proxyCentered s ν (B) (fun x=>-circleGap x) =
          -proxyCentered s ν B circleGap := by
      unfold proxyCentered
      simp_rw [mul_neg]
      have he : (-(∑ t∈s,B t*(circleGap t-∑ r∈s,ν r*circleGap r))) =
          ∑ t∈s,-(B t*(circleGap t-∑ r∈s,ν r*circleGap r)) := (Finset.sum_neg_distrib (fun t=>B t*(circleGap t-∑ r∈s,ν r*circleGap r))).symm
      rw [he]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_neg_distrib]
      ring
    rw [h,neg_neg]
    unfold proxyCentered originMean
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,←Finset.sum_mul]
    ring

-- Finite support split and correction-magnitude control.
theorem proxy_sum_abs_bound (s t : Finset ℝ) (B D : ℝ→ℝ)
    (ht : t⊆s) (_hB : ∀r∈s,0≤B r)
    (hD : ∀r∈s, |D r|≤ B r+4*(if r∈t then B r else 0)) :
    (∑ r∈s,|D r|)≤ (∑ r∈s,B r)+4*(∑ r∈t,B r) := by
  refine (sum_le_sum hD).trans_eq ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter]
  have he : s.filter (·∈t)=t := by
    ext r
    simp only [mem_filter]
    exact ⟨fun h=>h.2,fun h=>⟨ht h,h⟩⟩
  rw [he]

theorem proxy_origin_upper (s t : Finset ℝ) (B D v : ℝ→ℝ) (b c : ℝ)
    (hs : proxySpecial⊆s) (ht : t⊆s) (htd : Disjoint t proxySpecial)
    (hB : ∀r∈s,0≤B r) (hb : 0≤b) (hc : 0≤c)
    (hD : ∀r∈s, |D r|≤ B r+4*(if r∈t then B r else 0))
    (hDs : D (1/2)=b ∧ D (1/3)= -c ∧ D (2/3)= -c)
    (hv : ∀r∈s,|v r-v 0|≤circleGap r)
    (hxy : |v (1/2)-v (1/3)|≤1/6) (hxz : |v (1/2)-v (2/3)|≤1/6) :
    |proxyOrigin s D v|≤proxyCost b c+(∑ r∈s\proxySpecial,B r*circleGap r)+2*(∑ r∈t,B r) := by
  let u:=s\proxySpecial
  have hu : u⊆s := sdiff_subset
  have huT : t⊆u := by
    intro r hr
    exact mem_sdiff.mpr ⟨ht hr,fun hh=>Finset.disjoint_left.mp htd hr hh⟩
  have hsplit : proxyOrigin s D v =
      (∑ r∈proxySpecial,D r*(v r-v 0))+(∑ r∈u,D r*(v r-v 0)) := by
    unfold proxyOrigin u
    exact (Finset.sum_sdiff hs).symm.trans (add_comm _ _)
  have hsp : |∑ r∈proxySpecial,D r*(v r-v 0)|≤proxyCost b c := by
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
  have hupp : |∑ r∈u,D r*(v r-v 0)|≤(∑ r∈u,B r*circleGap r)+2*(∑ r∈t,B r) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hmono : (∑ r∈u, |D r*(v r-v 0)|)≤(∑ r∈u,(B r*circleGap r+2*(if r∈t then B r else 0))) := by
      apply sum_le_sum
      intro r hr
      have hG := circleGap_bounds r
      have hbr := hB r (hu hr)
      rw [abs_mul]
      have hh := mul_le_mul (hD r (hu hr)) (hv r (hu hr)) (abs_nonneg _) (by split <;> linarith)
      refine hh.trans ?_
      by_cases hrt : r∈t
      · simp only [if_pos hrt] at hh ⊢
        nlinarith [mul_le_mul_of_nonneg_left hG.2 hbr]
      · simp [hrt]
    refine hmono.trans_eq ?_
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter]
    have hfilter : u.filter (·∈t)=t := by
      ext r
      simp only [mem_filter]
      exact ⟨fun h=>h.2,fun h=>⟨huT h,h⟩⟩
    rw [hfilter]
  rw [hsplit]
  have h := abs_add_le (∑ r∈proxySpecial,D r*(v r-v 0)) (∑ r∈u,D r*(v r-v 0))
  linarith

/-- Finite normalized max-budget LP comparison. Inputs are the true
finite mass probability, the two raw nonresonant corrections and the
shared normalized transport I. Exact comparison of arbitrary LP tests;
the tail penalty uses only q>=7. -/
theorem normalized_maxLP_proxy_gap (s t : Finset ℝ) (ν B D : ℝ→ℝ) (b c M I : ℝ)
    (hs : proxySpecial⊆s) (h0 : 0∈s) (ht : t⊆s) (htd : Disjoint t proxySpecial)
    (hν : ∀r∈s,0≤ν r) (hνsum : (∑ r∈s,ν r)=1)
    (hB : ∀r∈s,0≤B r) (hb : 0≤b) (hc : 0≤c) (hM : 0<M) (hI : 0≤I)
    (hBs : B (1/2)=b ∧ B (1/3)=c ∧ B (2/3)=c)
    (hDs : D (1/2)=b ∧ D (1/3)= -c ∧ D (2/3)= -c)
    (hD : ∀r∈s, |D r|≤ B r+4*(if r∈t then B r else 0)) :
    (min (4*c/3) (2*b/3)-2*(∑ r∈t,B r)-
      (2*(∑ r∈s,B r)+4*(∑ r∈t,B r))*originMean s ν)/M ≤
       LPOptimal false s (proxyCoeff s ν B M) I-LPOptimal false s (proxyCoeff s ν D M) I := by
  let u:=s\proxySpecial
  let e:=originMean s ν
  let A:=∑ r∈s,B r
  let T:=∑ r∈t,B r
  let R:=∑ r∈u,B r*circleGap r
  have he : 0≤e := sum_nonneg (fun r hr=>mul_nonneg (hν r hr) (circleGap_bounds r).1)
  have hl := proxyCoeff_lower s ν B M I
  have hsplit : (∑ r∈s,B r*circleGap r)=b/2+2*c/3+R := by
    unfold R u
    rw [←Finset.sum_sdiff hs,add_comm,proxySpecial_sum]
    have hv:=proxySpecial_values
    rw [hBs.1,hBs.2.1,hBs.2.2,hv.1,hv.2.1,hv.2.2.1]
    ring
  rw [hsplit] at hl
  change (b/2+2*c/3+R)/M-A*e/M+I≤_ at hl
  have hupp : LPOptimal false s (proxyCoeff s ν D M) I≤
      (proxyCost b c+R+2*T+(A+4*T)*e)/M+I := by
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
    have h1 := proxy_origin_upper s t B D v b c hs ht htd hB hb hc hD hDs hv hxy hxz
    have h2 := proxyCenter_upper s ν D v hν hνsum hv
    have h3 := proxy_sum_abs_bound s t B D ht hB hD
    have h4 := mul_le_mul_of_nonneg_right h3 he
    have hh : -proxyCentered s ν D v≤proxyCost b c+R+2*T+(A+4*T)*e := by
      refine (neg_le_abs _).trans ?_
      change |proxyOrigin s D v|+(∑ r∈s,|D r|)*e ≥ _ at h2
      change (∑ r∈s,|D r|)*e≤(A+4*T)*e at h4
      linarith
    rw [proxyCoeff_objective]
    exact add_le_add (div_le_div_of_nonneg_right hh hM.le) (mul_le_of_le_one_left hI hL1)
  have hsave := proxySaving b c
  have hh : (min (4*c/3) (2*b/3)-2*T-(2*A+4*T)*e)/M =
      ((b/2+2*c/3+R)/M-A*e/M+I) -
        ((proxyCost b c+R+2*T+(A+4*T)*e)/M+I) := by
    rw [←hsave]
    ring
  change _/M≤_
  rw [hh]
  linarith

#print axioms proxy_origin_upper
#print axioms normalized_maxLP_proxy_gap
end NormalizedQuarticGap
