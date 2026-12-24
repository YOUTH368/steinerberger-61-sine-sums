/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticSumProxyCompare
import NormalizedQuarticSumProxyBoost
set_option warningAsError true
noncomputable section
open Finset Set Filter MeasureTheory
namespace NormalizedQuarticGap
open SingleModeSuperquadratic Stein61

theorem sumProxy_centered_abs (s : Finset ℝ) (ν D v : ℝ→ℝ) (G L : ℝ)
    (hν : ∀r∈s,0≤ν r) (hνsum : (∑ r∈s,ν r)=1)
    (hf : LPFeasible true s G L v) :
    |proxyCentered s ν D v|≤(∑ r∈s,|D r|)*min (L/2) (2*G) := by
  let u := min (L/2) (2*G)
  have hu : 0≤u := le_min (by linarith [hf.1.2.1]) (by linarith [hf.1.1])
  have hr : ∀r∈s, |v r-∑ t∈s,ν t*v t|≤u := by
    intro r hr
    have he : v r-(∑ t∈s,ν t*v t)=∑ t∈s,ν t*(v r-v t) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib,←Finset.sum_mul,hνsum,one_mul]
    rw [he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑ t∈s,ν t*u := by
        apply sum_le_sum
        intro t ht
        rw [abs_mul,abs_of_nonneg (hν t ht)]
        exact mul_le_mul_of_nonneg_left ((sumTrunc_pair s G L v hf r t hr ht).trans
          (sumTrunc_upper G L (r-t) hf.1.2.1)) (hν t ht)
      _=u := by rw [←Finset.sum_mul,hνsum,one_mul]
  unfold proxyCentered
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _≤∑ r∈s,|D r| * u := by
      apply sum_le_sum
      intro r hr'
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hr r hr') (abs_nonneg _)
    _=_ := by rw [←Finset.sum_mul]

theorem sumProxy_boundary_scaled_boost (s : Finset ℝ) (ν B : ℝ→ℝ) (M I b c β : ℝ)
    (hs : proxySpecial⊆s) (h0 : 0∈s) (hν : ∀r∈s,0≤ν r)
    (hνsum : (∑ r∈s,ν r)=1) (hB : ∀r∈s,0≤B r) (hM : 0<M)
    (hBs : B (1/2)=b ∧ B (1/3)=c ∧ B (2/3)=c)
    (hboost : I+7*β≤2*(b+2*c)-2*(∑ r∈s,B r)*(1-ν 0)) :
    I+β≤M*LPOptimal true s (proxyCoeff s ν B M) (I/M) := by
  have h := sumRootTest_fixed_boost s ν B M (I/M) b c hs h0 hν hνsum hB hM hBs
  have hh := mul_le_mul_of_nonneg_left h hM.le
  have he :
      M*((2*(b+2*c)-2*(∑ r∈s,B r)*(1-ν 0))/(7*M)+(6/7)*(I/M)) =
      (2*(b+2*c)-2*(∑ r∈s,B r)*(1-ν 0)+6*I)/7 := by field_simp
  rw [he] at hh
  linarith

/-- Final abstract finite sum-budget normalized comparison. The transport
moment I is unnormalized; the actual LP transport input is I/M.
The coefficient lower and moment upper are explicit scalar hypotheses. -/
theorem normalized_sumLP_proxy_gap (s t : Finset ℝ) (ν B D : ℝ→ℝ)
    (b c M I β K m : ℝ)
    (hs : proxySpecial⊆s) (h0 : 0∈s) (ht : t⊆s) (htd : Disjoint t proxySpecial)
    (hν : ∀r∈s,0≤ν r) (hνsum : (∑ r∈s,ν r)=1)
    (hB : ∀r∈s,0≤B r) (hb : 0≤b) (hc : 0≤c) (hM : 0<M) (hI : 0≤I)
    (hBs : B (1/2)=b ∧ B (1/3)=c ∧ B (2/3)=c)
    (hDs : D (1/2)=b ∧ D (1/3)= -c ∧ D (2/3)= -c)
    (hD : ∀r∈s, |D r|≤ B r+4*(if r∈t then B r else 0))
    (hβ : 0<β) (hK : 0<K) (hm : 0<m)
    (hboost : I+7*β≤2*(b+2*c)-2*(∑ r∈s,B r)*(1-ν 0))
    (hKcap : (∑ r∈s,B r)+4*(∑ r∈t,B r)≤K)
    (hmargin : m≤min b (2*c)-4*(∑ r∈t,B r)-
      (2*(∑ r∈s,B r)+4*(∑ r∈t,B r))*(1-ν 0)) :
    min (β/2) (m*(β/(2*K)))/M ≤
      LPOptimal true s (proxyCoeff s ν B M) (I/M) -
      LPOptimal true s (proxyCoeff s ν D M) (I/M) := by
  let P := LPOptimal true s (proxyCoeff s ν B M) (I/M)
  have hP := sumProxy_boundary_scaled_boost s ν B M I b c β hs h0 hν hνsum hB hM hBs hboost
  have hupper : LPOptimal true s (proxyCoeff s ν D M) (I/M) ≤
      P-min (β/2) (m*(β/(2*K)))/M := by
    unfold LPOptimal
    apply csSup_le (LPValues_nonempty _ _ _ _)
    rintro z ⟨G,L,v,hf,rfl⟩
    let u := min (L/2) (2*G)
    let Q := rootObjective s (proxyCoeff s ν D M) (I/M) v L
    have hu : 0≤u := le_min (by linarith [hf.1.2.1]) (by linarith [hf.1.1])
    have habs := sumProxy_centered_abs s ν D v G L hν hνsum hf
    have hDcap := (proxy_sum_abs_bound s t B D ht hB hD).trans hKcap
    have hnum : -proxyCentered s ν D v≤K*u :=
      (neg_le_abs _).trans (habs.trans (mul_le_mul_of_nonneg_right hDcap hu))
    have hQ : M*Q≤I+K*u := by
      unfold Q
      rw [proxyCoeff_objective]
      have he : M*(-proxyCentered s ν D v/M+L*(I/M)) =
          -proxyCentered s ν D v+L*I := by field_simp
      rw [he]
      linarith [mul_le_mul_of_nonneg_right hf.1.2.2.2.1 hI]
    have hsame := sumProxy_same_budget s t ν B D v b c M (I/M) G L hs h0 ht htd hν hνsum hB hb hc hM hBs hDs hD hf
    have hsame' : m*u/M≤P-Q :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmargin hu) hM.le).trans hsame
    have hcomp : m*u≤M*P-M*Q := by
      have hh := (div_le_iff₀ hM).mp hsame'
      nlinarith
    have hsplit := sumProxy_budget_split (M*P) I β K m u (M*P) (M*Q)
      hβ hK hm hP le_rfl hQ hcomp
    have hsplit' : min (β/2) (m*(β/(2*K)))/M≤P-Q := by
      apply (div_le_iff₀ hM).mpr
      nlinarith 
    change Q≤P-min (β/2) (m*(β/(2*K)))/M
    linarith
  change _≤P-LPOptimal true s (proxyCoeff s ν D M) (I/M)
  linarith

#print axioms sumProxy_centered_abs
#print axioms sumProxy_boundary_scaled_boost
#print axioms normalized_sumLP_proxy_gap
end NormalizedQuarticGap
