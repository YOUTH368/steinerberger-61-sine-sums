/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
open Set Filter Finset
open scoped Topology BigOperators
namespace QuarticSharpScalarTail

/-- Dominating scalar weight for the actual p=4 frequency-product majorant. -/
def f (x : ℝ) : ℝ := x^(-4/3:ℝ)*(1+Real.log x)

def H (x : ℝ) : ℝ := 3*x^(-1/3:ℝ)*(4+Real.log x)

theorem f_nonneg {x : ℝ} (hx : 1≤x) : 0≤f x := by
  unfold f
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith [Real.log_nonneg hx])

theorem H_nonneg {x : ℝ} (hx : 1≤x) : 0≤H x := by
  unfold H
  have hlog := Real.log_nonneg hx
  positivity

theorem f_hasDerivAt {x : ℝ} (hx : 0<x) :
    HasDerivAt f (x^(-7/3:ℝ)*(1-(4/3:ℝ)*(1+Real.log x))) x := by
  have hpow := Real.hasDerivAt_rpow_const (p:=(-4/3:ℝ)) (Or.inl hx.ne')
  have hlog := (Real.hasDerivAt_log hx.ne').const_add 1
  have h := hpow.mul hlog
  have he : x^(-4/3:ℝ)*x⁻¹=x^(-7/3:ℝ) := by
    rw [←Real.rpow_neg_one,←Real.rpow_add hx,show (-4/3:ℝ)+(-1)=-7/3 by norm_num]
  have hde : (-4/3:ℝ)*x^((-4/3:ℝ)-1)*(1+Real.log x)+x^(-4/3:ℝ)*x⁻¹ =
      x^(-7/3:ℝ)*(1-(4/3:ℝ)*(1+Real.log x)) := by
    rw [show (-4/3:ℝ)-1=(-7/3:ℝ) by norm_num,he]
    ring
  rw [hde] at h
  exact h

theorem H_hasDerivAt {x : ℝ} (hx : 0<x) : HasDerivAt H (-f x) x := by
  have hpow := (Real.hasDerivAt_rpow_const (p:=(-1/3:ℝ)) (Or.inl hx.ne')).const_mul 3
  have hlog := (Real.hasDerivAt_log hx.ne').const_add 4
  have h := hpow.mul hlog
  have he : x^(-1/3:ℝ)*x⁻¹=x^(-4/3:ℝ) := by
    rw [←Real.rpow_neg_one,←Real.rpow_add hx,show (-1/3:ℝ)+(-1)=-4/3 by norm_num]
  have hde : 3*((-1/3:ℝ)*x^((-1/3:ℝ)-1))*(4+Real.log x)+3*x^(-1/3:ℝ)*x⁻¹ = -f x := by
    rw [show (-1/3:ℝ)-1=(-4/3:ℝ) by norm_num]
    rw [show 3*x^(-1/3:ℝ)*x⁻¹=3*(x^(-1/3:ℝ)*x⁻¹) by ring,he]
    unfold f
    ring
  rw [hde] at h
  exact h

/-- The logarithmic power envelope is decreasing from 1 onward. -/
theorem f_antitoneOn : AntitoneOn f (Ici 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (1:ℝ))
  · intro x hx
    exact (f_hasDerivAt (show 0<x by linarith [mem_Ici.mp hx])).continuousAt.continuousWithinAt
  · intro x hx
    have hx1 : 1≤x := interior_subset hx
    exact (f_hasDerivAt (show 0<x by linarith)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx1 : 1≤x := interior_subset hx
    rw [(f_hasDerivAt (show 0<x by linarith)).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by linarith) _)
      (by linarith [Real.log_nonneg hx1])

/-- One-step integral comparison via MVT, requiring no improper integral
or interchange of limit and integral. -/
theorem f_step_le {x : ℝ} (hx : 1≤x) : f (x+1)≤H x-H (x+1) := by
  have hcont : ContinuousOn H (Icc x (x+1)) := by
    intro y hy
    exact (H_hasDerivAt (show 0<y by linarith [hy.1])).continuousAt.continuousWithinAt
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope H (fun y=>-f y)
    (show x<x+1 by linarith) hcont
    (fun y hy=>H_hasDerivAt (show 0<y by linarith [hy.1]))
  have hc1 : 1≤c := by linarith [hc.1]
  have hcx : c≤x+1 := hc.2.le
  have hf := f_antitoneOn (show c∈Ici (1:ℝ) from hc1)
    (show x+1∈Ici (1:ℝ) from (show 1≤x+1 by linarith)) hcx
  have hden : x+1-x=1 := by ring
  rw [hden,div_one] at he
  linarith

/-- All finite tails after the first point N are bounded by the explicit
antiderivative value H(N). -/
theorem f_sum_tail_le (N M : ℕ) (hN : 1≤N) :
    (∑ i ∈ range M, f ((N:ℝ)+(i:ℝ)+1))≤H N := by
  have htel : (∑ i ∈ range M, f ((N:ℝ)+(i:ℝ)+1))≤
      H N-H ((N:ℝ)+(M:ℝ)) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ,Nat.cast_succ]
      have hstep := f_step_le (show 1≤(N:ℝ)+(M:ℝ) by
        have hN' : (1:ℝ)≤N := by exact_mod_cast hN
        linarith [Nat.cast_nonneg (α:=ℝ) M])
      rw [show (N:ℝ)+((M:ℝ)+1)=(N:ℝ)+(M:ℝ)+1 by ring]
      linarith
  have h := H_nonneg (show 1≤(N:ℝ)+(M:ℝ) by
    have hN' : (1:ℝ)≤N := by exact_mod_cast hN
    linarith [Nat.cast_nonneg (α:=ℝ) M])
  linarith

theorem f_tsum_tail_summable (N : ℕ) (hN : 1≤N) :
    Summable (fun i:ℕ=>f ((N:ℝ)+(i:ℝ)+1)) := by
  apply summable_of_sum_range_le (c:=H N)
  · intro i
    apply f_nonneg
    have hn : (1:ℝ)≤N := by exact_mod_cast hN
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  · intro M
    exact f_sum_tail_le N M hN

theorem f_tsum_tail_after_le (N : ℕ) (hN : 1≤N) :
    (∑' i:ℕ, f ((N:ℝ)+(i:ℝ)+1))≤H N :=
  (f_tsum_tail_summable N hN).tsum_le_of_sum_range_le (fun M=>f_sum_tail_le N M hN)

theorem f_tsum_tail_le (N : ℕ) (hN : 1≤N) :
    (∑' i:ℕ, f ((N:ℝ)+(i:ℝ)))≤
      ((N:ℝ)^(-1/3:ℝ))*(13+4*Real.log (N:ℝ)) := by
  have hs : Summable (fun i:ℕ=>f ((N:ℝ)+(i:ℝ))) := by
    apply (summable_nat_add_iff 1).mp
    apply (f_tsum_tail_summable N hN).congr
    intro i
    simp only [Nat.cast_add,Nat.cast_one]
    ring_nf
  have ht := f_tsum_tail_after_le N hN
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero,add_zero,Nat.cast_succ]
  have hN' : (1:ℝ)≤N := by exact_mod_cast hN
  have hn : 0<(N:ℝ) := by linarith
  have he : (∑' i:ℕ,f ((N:ℝ)+((i:ℝ)+1))) =
      ∑' i:ℕ,f ((N:ℝ)+(i:ℝ)+1) := by
    congr 1
    funext i
    congr 1
    ring
  rw [he]
  have hp : (N:ℝ)^(-4/3:ℝ)≤(N:ℝ)^(-1/3:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN' (by norm_num)
  have hlog : 0≤1+Real.log (N:ℝ) := by linarith [Real.log_nonneg hN']
  unfold f H at *
  nlinarith [mul_le_mul_of_nonneg_right hp hlog]

#print axioms f_antitoneOn
#print axioms f_step_le
#print axioms f_tsum_tail_le
end QuarticSharpScalarTail
