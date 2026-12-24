/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticSumProxySkeleton
set_option warningAsError true
noncomputable section
open Finset Set Filter MeasureTheory
namespace NormalizedQuarticGap
open SingleModeSuperquadratic Stein61

def sumTrunc (G L r : ℝ) : ℝ := min (L*circleGap r) (2*G)

def sumRootTest (G L r : ℝ) : ℝ := G-sumTrunc G L r

theorem sumTrunc_nonneg (G L r : ℝ) (hG : 0≤G) (hL : 0≤L) : 0≤sumTrunc G L r := by
  unfold sumTrunc
  exact le_min (mul_nonneg hL (circleGap_bounds r).1) (by linarith)

theorem sumTrunc_upper (G L r : ℝ) (hL : 0≤L) :
    sumTrunc G L r≤min (L/2) (2*G) := by
  unfold sumTrunc
  apply min_le_min_right
  nlinarith [mul_le_mul_of_nonneg_left (circleGap_bounds r).2 hL]

theorem sumTrunc_zero (G L : ℝ) (hG : 0≤G) : sumTrunc G L 0=0 := by
  have hz : circleGap 0=0 := by simp [circleGap]
  unfold sumTrunc
  rw [hz,mul_zero,min_eq_left (by linarith)]

theorem sumRootTest_feasible (s : Finset ℝ) (G L : ℝ) (h : BLBudget true G L) :
    LPFeasible true s G L (sumRootTest G L) := by
  refine ⟨h,?_,?_⟩
  · intro r _
    have hn := sumTrunc_nonneg G L r h.1 h.2.1
    have hu : sumTrunc G L r≤2*G := min_le_right _ _
    rw [sumRootTest,abs_le]
    constructor <;> linarith
  · intro r _ t _
    have hbase := periodic_lip_circle circleGap circleGap_periodic 1
      (fun x y=>by simpa using circleGap_lipschitz x y) r t
    rw [one_mul,abs_le] at hbase
    have h1 := mul_le_mul_of_nonneg_left hbase.1 h.2.1
    have h2 := mul_le_mul_of_nonneg_left hbase.2 h.2.1
    have hg := (circleGap_bounds (r-t)).1
    unfold sumRootTest sumTrunc
    rw [abs_le]
    rcases le_total (L*circleGap r) (2*G) with hr|hr <;>
      rcases le_total (L*circleGap t) (2*G) with ht|ht <;>
      simp only [min_eq_left, min_eq_right, *] <;>
      constructor <;> nlinarith [mul_nonneg h.2.1 hg]

theorem sumTrunc_pair (s : Finset ℝ) (G L : ℝ) (v : ℝ→ℝ)
    (hv : LPFeasible true s G L v) (r t : ℝ) (hr:r∈s) (ht:t∈s) :
    |v r-v t|≤sumTrunc G L (r-t) := by
  unfold sumTrunc
  exact le_min (hv.2.2 r hr t ht) (by
    have h1 := abs_sub_le (v r) 0 (v t)
    simp only [sub_zero,zero_sub,abs_neg] at h1
    linarith [hv.2.1 r hr,hv.2.1 t ht])

theorem sumRootTest_objective (s : Finset ℝ) (ν B : ℝ→ℝ) (M I G L : ℝ)
    (h : BLBudget true G L) (hνsum : (∑ r∈s,ν r)=1) :
    ((∑ r∈s,B r*sumTrunc G L r)-(∑ r∈s,B r)*(∑ r∈s,ν r*sumTrunc G L r))/M+L*I
      ≤ LPOptimal true s (proxyCoeff s ν B M) I := by
  unfold LPOptimal
  apply le_csSup (LPValues_bdd true _ _ _)
  refine ⟨G,L,sumRootTest G L,sumRootTest_feasible s G L h,?_⟩
  rw [proxyCoeff_objective]
  unfold proxyCentered sumRootTest
  have hmean : (∑ t∈s,ν t*(G-sumTrunc G L t)) =
      G-(∑ t∈s,ν t*sumTrunc G L t) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,←Finset.sum_mul,hνsum,one_mul]
  rw [hmean]
  simp_rw [show ∀ r, G-sumTrunc G L r-(G-∑ t∈s,ν t*sumTrunc G L t) =
    -(sumTrunc G L r-∑ t∈s,ν t*sumTrunc G L t) by intro; ring,mul_neg,Finset.sum_neg_distrib,neg_neg,mul_sub]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul]

#print axioms sumRootTest_feasible
#print axioms sumTrunc_pair
#print axioms sumRootTest_objective
end NormalizedQuarticGap
