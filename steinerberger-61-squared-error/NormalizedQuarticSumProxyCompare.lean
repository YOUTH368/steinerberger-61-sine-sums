/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticSumProxyOrigin
set_option warningAsError true
noncomputable section
open Finset Set Filter MeasureTheory
namespace NormalizedQuarticGap
open SingleModeSuperquadratic Stein61

theorem sumProxy_same_budget (s t : Finset ℝ) (ν B D v : ℝ→ℝ) (b c M I G L : ℝ)
    (hs : proxySpecial⊆s) (h0 : 0∈s) (ht : t⊆s) (htd : Disjoint t proxySpecial)
    (hν : ∀r∈s,0≤ν r) (hνsum : (∑ r∈s,ν r)=1)
    (hB : ∀r∈s,0≤B r) (hb : 0≤b) (hc : 0≤c) (hM : 0<M)
    (hBs : B (1/2)=b ∧ B (1/3)=c ∧ B (2/3)=c)
    (hDs : D (1/2)=b ∧ D (1/3)= -c ∧ D (2/3)= -c)
    (hD : ∀r∈s, |D r|≤ B r+4*(if r∈t then B r else 0))
    (hf : LPFeasible true s G L v) :
    ((min b (2*c)-4*(∑ r∈t,B r)-
      (2*(∑ r∈s,B r)+4*(∑ r∈t,B r))*(1-ν 0))*min (L/2) (2*G))/M
      ≤ LPOptimal true s (proxyCoeff s ν B M) I -
        rootObjective s (proxyCoeff s ν D M) I v L := by
  let d := sumTrunc G L
  let u := min (L/2) (2*G)
  let w := min (L/3) (2*G)
  let a := min (L/6) (2*G)
  let A := ∑ r∈s,B r
  let T := ∑ r∈t,B r
  let R := ∑ r∈s\proxySpecial,B r*d r
  let e := 1-ν 0
  have hA : 0≤A := sum_nonneg hB
  have hu : 0≤u := le_min (by linarith [hf.1.2.1]) (by linarith [hf.1.1])
  have he : 0≤e := by
    have hh := Finset.single_le_sum hν h0
    rw [hνsum] at hh
    linarith
  have hv : ∀r∈s,|v r-v 0|≤d r := by
    intro r hr
    simpa only [sub_zero] using sumTrunc_pair s G L v hf r 0 hr h0
  have hd : ∀r∈s,d r≤u := fun r _=>sumTrunc_upper G L r hf.1.2.1
  have hsp : d (1/2)=u ∧ d (1/3)=w ∧ d (2/3)=w := by
    simp only [d,u,w,sumTrunc,proxySpecial_values,mul_one_div]
    exact ⟨trivial,trivial,trivial⟩
  have hm2 : (1/2:ℝ)∈s := hs (by norm_num [proxySpecial])
  have hm3 : (1/3:ℝ)∈s := hs (by norm_num [proxySpecial])
  have hm4 : (2/3:ℝ)∈s := hs (by norm_num [proxySpecial])
  have hxy : |v (1/2)-v (1/3)|≤a := by
    simpa only [a,sumTrunc,proxySpecial_values.2.2.2.1,mul_one_div] using sumTrunc_pair s G L v hf _ _ hm2 hm3
  have hxz : |v (1/2)-v (2/3)|≤a := by
    simpa only [a,sumTrunc,proxySpecial_values.2.2.2.2,mul_one_div] using sumTrunc_pair s G L v hf _ _ hm2 hm4
  have hOrigin := sumProxy_origin_upper s t B D v d b c u w a hs ht htd hB hb hc hD hDs hv hd hsp hxy hxz
  have hmean := sumProxy_mean_abs s ν v u h0 hν hνsum (fun r hr=>(hv r hr).trans (hd r hr))
  have habs := proxy_sum_abs_bound s t B D ht hB hD
  have hn : (∑ r∈s,ν r*d r)≤u*e := by
    rw [←Finset.sum_erase_add _ _ h0]
    have hz : d 0=0 := sumTrunc_zero G L hf.1.1
    rw [hz,mul_zero,add_zero]
    have hsum : (∑ r∈s.erase 0,ν r)=e := by
      have hh := Finset.sum_erase_add s ν h0
      rw [hνsum] at hh
      unfold e
      linarith
    calc
      _≤∑ r∈s.erase 0,ν r*u := sum_le_sum (fun r hr=>mul_le_mul_of_nonneg_left
        (hd r (mem_of_mem_erase hr)) (hν r (mem_of_mem_erase hr)))
      _=_ := by rw [←Finset.sum_mul,hsum]; ring
  have hsum : (∑ r∈s,B r*d r)=b*u+2*c*w+R := by
    unfold R
    rw [←Finset.sum_sdiff hs,add_comm,proxySpecial_sum,hBs.1,hBs.2.1,hBs.2.2,hsp.1,hsp.2.1,hsp.2.2]
    ring
  have hlo := sumRootTest_objective s ν B M I G L hf.1 hνsum
  change ((∑ r∈s,B r*d r)-A*(∑ r∈s,ν r*d r))/M+L*I≤_ at hlo
  rw [hsum] at hlo
  have hlo' : (b*u+2*c*w+R-A*(u*e))/M+L*I≤LPOptimal true s (proxyCoeff s ν B M) I :=
    (add_le_add (div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hn hA]) hM.le) le_rfl).trans hlo
  have hCentered : -proxyCentered s ν D v≤sumProxyCost b c u w a+R+4*u*T+(A+4*T)*(u*e) := by
    rw [proxyCentered_eq]
    refine (neg_le_abs _).trans ((abs_add_le _ _).trans ?_)
    rw [abs_mul]
    have hp := mul_le_mul (Finset.abs_sum_le_sum_abs D s) hmean (abs_nonneg _) (sum_nonneg fun _ _=>abs_nonneg _)
    have hq := mul_le_mul_of_nonneg_right habs (mul_nonneg hu he)
    change |proxyOrigin s D v|≤sumProxyCost b c u w a+R+4*u*T at hOrigin
    change (∑ r∈s,|D r|)*(u*e)≤(A+4*T)*(u*e) at hq
    linarith
  have haw : a≤w := by
    apply min_le_min_right
    linarith [hf.1.2.1]
  have hsave := sumProxy_saving b c u w a hb hc haw
  rw [proxyCoeff_objective]
  change ((min b (2*c)-4*T-(2*A+4*T)*e)*u)/M≤_
  have hup := div_le_div_of_nonneg_right hCentered hM.le
  have hsave' := div_le_div_of_nonneg_right hsave hM.le
  have heq : ((min b (2*c)-4*T-(2*A+4*T)*e)*u)/M =
      min b (2*c)*u/M + (b*u+2*c*w+R-A*(u*e))/M -
      (sumProxyCost b c u w a+R+4*u*T+(A+4*T)*(u*e))/M -
      (b*u+2*c*w-sumProxyCost b c u w a)/M := by ring
  rw [heq]
  linarith

#print axioms sumProxy_same_budget
end NormalizedQuarticGap
