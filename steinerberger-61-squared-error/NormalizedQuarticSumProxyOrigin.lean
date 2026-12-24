/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticSumProxyMetric
set_option warningAsError true
noncomputable section
open Finset Set Filter MeasureTheory
namespace NormalizedQuarticGap
open SingleModeSuperquadratic Stein61

theorem sumProxy_origin_upper (s t : Finset ℝ) (B D v d : ℝ→ℝ) (b c u w a : ℝ)
    (hs : proxySpecial⊆s) (ht : t⊆s) (htd : Disjoint t proxySpecial)
    (hB : ∀r∈s,0≤B r) (hb : 0≤b) (hc : 0≤c)
    (hD : ∀r∈s, |D r|≤ B r+4*(if r∈t then B r else 0))
    (hDs : D (1/2)=b ∧ D (1/3)= -c ∧ D (2/3)= -c)
    (hv : ∀r∈s,|v r-v 0|≤d r) (hd : ∀r∈s,d r≤u)
    (hsp : d (1/2)=u ∧ d (1/3)=w ∧ d (2/3)=w)
    (hxy : |v (1/2)-v (1/3)|≤a) (hxz : |v (1/2)-v (2/3)|≤a) :
    |proxyOrigin s D v|≤sumProxyCost b c u w a+(∑ r∈s\proxySpecial,B r*d r)+4*u*(∑ r∈t,B r) := by
  let k:=s\proxySpecial
  have hk : k⊆s := sdiff_subset
  have hkT : t⊆k := by
    intro r hr
    exact mem_sdiff.mpr ⟨ht hr,fun hh=>Finset.disjoint_left.mp htd hr hh⟩
  have hsplit : proxyOrigin s D v =
      (∑ r∈proxySpecial,D r*(v r-v 0))+(∑ r∈k,D r*(v r-v 0)) := by
    unfold proxyOrigin k
    exact (Finset.sum_sdiff hs).symm.trans (add_comm _ _)
  have hsp' : |∑ r∈proxySpecial,D r*(v r-v 0)|≤sumProxyCost b c u w a := by
    rw [proxySpecial_sum,hDs.1,hDs.2.1,hDs.2.2]
    have h1 := hv (1/2) (hs (by norm_num [proxySpecial]))
    have h2 := hv (1/3) (hs (by norm_num [proxySpecial]))
    have h3 := hv (2/3) (hs (by norm_num [proxySpecial]))
    rw [hsp.1] at h1
    rw [hsp.2.1] at h2
    rw [hsp.2.2] at h3
    have hxy' : |(v (1/2)-v 0)-(v (1/3)-v 0)|≤a := by simpa only [sub_sub_sub_cancel_right] using hxy
    have hxz' : |(v (1/2)-v 0)-(v (2/3)-v 0)|≤a := by simpa only [sub_sub_sub_cancel_right] using hxz
    have h := sumProxy_test_abs b c u w a _ _ _ hb hc h1 h2 h3 hxy' hxz'
    convert h using 1
    ring_nf
  have hkpp : |∑ r∈k,D r*(v r-v 0)|≤(∑ r∈k,B r*d r)+4*u*(∑ r∈t,B r) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hmono : (∑ r∈k, |D r*(v r-v 0)|)≤(∑ r∈k,(B r*d r+4*u*(if r∈t then B r else 0))) := by
      apply sum_le_sum
      intro r hr
      have hbr := hB r (hk hr)
      rw [abs_mul]
      have hh := mul_le_mul (hD r (hk hr)) (hv r (hk hr)) (abs_nonneg _) (by split <;> linarith)
      refine hh.trans ?_
      by_cases hrt : r∈t
      · simp only [if_pos hrt] at hh ⊢
        nlinarith [mul_le_mul_of_nonneg_left (hd r (hk hr)) hbr]
      · simp [hrt]
    refine hmono.trans_eq ?_
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter]
    have hfilter : k.filter (·∈t)=t := by
      ext r
      simp only [mem_filter]
      exact ⟨fun h=>h.2,fun h=>⟨hkT h,h⟩⟩
    rw [hfilter]
  rw [hsplit]
  have h := abs_add_le (∑ r∈proxySpecial,D r*(v r-v 0)) (∑ r∈k,D r*(v r-v 0))
  linarith

theorem sumProxy_mean_abs (s : Finset ℝ) (ν v : ℝ→ℝ) (u : ℝ)
    (h0 : 0∈s) (hν : ∀r∈s,0≤ν r) (hνsum : (∑ r∈s,ν r)=1)
    (hv : ∀r∈s,|v r-v 0|≤u) :
    |v 0-(∑ t∈s,ν t*v t)|≤u*(1-ν 0) := by
  have h : v 0-(∑ t∈s,ν t*v t)=∑ t∈s,ν t*(v 0-v t) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,←Finset.sum_mul,hνsum,one_mul]
  rw [h,←Finset.sum_erase_add _ _ h0,sub_self,mul_zero,add_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum : (∑ r∈s.erase 0,ν r)=1-ν 0 := by
    have hh := Finset.sum_erase_add s ν h0
    rw [hνsum] at hh
    linarith
  calc
    _≤∑ r∈s.erase 0,ν r*u := by
      apply sum_le_sum
      intro r hr
      have hr' := Finset.mem_of_mem_erase hr
      rw [abs_mul,abs_of_nonneg (hν r hr'),abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hv r hr') (hν r hr')
    _=_ := by rw [←Finset.sum_mul,hsum]; ring

#print axioms sumProxy_origin_upper
#print axioms sumProxy_mean_abs
end NormalizedQuarticGap
