/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
set_option warningAsError true
noncomputable section
open Filter Topology
open scoped Topology
namespace SineSquareTail

def adaptiveExponent (p : ℝ) : ℝ := (p-1)/p

def adaptiveModeCutoff (n : ℕ) (p : ℝ) : ℕ := ⌊(n:ℝ)^(adaptiveExponent p)/4⌋₊

theorem adaptiveExponent_arithmetic (p : ℝ) (hp : 1<p) :
    let α := adaptiveExponent p
    0<α ∧ α<1 ∧ α<p-1 ∧
      1-p+α*(p-1)= -α ∧ 1-α*(5-2*p)>0 ∧
      (p≤2 → α≤1/2) := by
  have hp0 : 0<p := by linarith
  dsimp [adaptiveExponent]
  refine ⟨div_pos (sub_pos.mpr hp) hp0,?_,?_,?_,?_,?_⟩
  · exact (div_lt_one hp0).2 (by linarith)
  · apply (div_lt_iff₀ hp0).2
    nlinarith [sq_pos_of_pos (sub_pos.mpr hp)]
  · field_simp [hp0.ne']; ring
  · apply sub_pos.mpr
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hp0).2
    nlinarith [sq_nonneg (2*p-3)]
  · intro h
    apply (div_le_iff₀ hp0).2
    linarith

theorem adaptive_cutoff_constraints (n : ℕ) (hn : 1≤n) (p : ℝ) (hp : 1<p)
    (hlarge : 8≤(n:ℝ)^(adaptiveExponent p))
    (hQlarge : 4≤(n:ℝ)^(1-adaptiveExponent p)) :
    let M := adaptiveModeCutoff n p
    let α := adaptiveExponent p
    0<M ∧ 2*M≤n ∧
    (n:ℝ)^α/8≤(M:ℝ) ∧ (M:ℝ)≤(n:ℝ)^α/4 ∧
    2≤(n:ℝ)/(8*(M:ℝ)) ∧
    (p≤2 → 1≤(n:ℝ)/(8*(M:ℝ)^2)) := by
  let M := adaptiveModeCutoff n p
  let α := adaptiveExponent p
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  obtain ⟨hα,hα1,_,_,_,hαsmall⟩ := adaptiveExponent_arithmetic p hp
  change 0<α at hα
  change α<1 at hα1
  change 8≤(n:ℝ)^α at hlarge
  change 4≤(n:ℝ)^(1-α) at hQlarge
  have hMle : (M:ℝ)≤(n:ℝ)^α/4 := Nat.floor_le (by positivity)
  have hMlt : (n:ℝ)^α/4<(M:ℝ)+1 := Nat.lt_floor_add_one _
  have hMlow : (n:ℝ)^α/8≤(M:ℝ) := by linarith
  have hM0 : 0<(M:ℝ) := by linarith
  have hM : 0<M := by exact_mod_cast hM0
  have hMn : (2:ℝ)*(M:ℝ)≤(n:ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hn1 hα1.le
    rw [Real.rpow_one] at h
    linarith
  have hQ : 2≤(n:ℝ)/(8*(M:ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    have h := mul_le_mul_of_nonneg_right hQlarge (Real.rpow_nonneg hn0.le α)
    rw [← Real.rpow_add hn0,show 1-α+α=1 by ring,Real.rpow_one] at h
    linarith
  refine ⟨hM,by exact_mod_cast hMn,hMlow,hMle,hQ,?_⟩
  intro hsmall
  have hhalf : α≤1/2 := hαsmall hsmall
  have hMsq : (M:ℝ)^2≤((n:ℝ)^α/4)^2 :=
    pow_le_pow_left₀ hM0.le hMle 2
  have hpow : ((n:ℝ)^α/4)^2≤(n:ℝ)/16 := by
    have h := Real.rpow_le_rpow_of_exponent_le hn1 (show α*2≤1 by linarith)
    rw [Real.rpow_one,Real.rpow_mul hn0.le,Real.rpow_two] at h
    nlinarith
  apply (le_div_iff₀ (by positivity)).2
  nlinarith

/-- The adaptive cutoff is compatible with all geometry for large n and its
two dominant error scales are bounded by multiples of n^(-(p-1)/p). -/
theorem adaptive_cutoff_terms (n : ℕ) (hn : 1≤n) (p : ℝ) (hp : 1<p)
    (hlarge : 8≤(n:ℝ)^(adaptiveExponent p))
    (hQlarge : 4≤(n:ℝ)^(1-adaptiveExponent p)) :
    let M := adaptiveModeCutoff n p
    let α := adaptiveExponent p
    1/(M:ℝ)≤8*(n:ℝ)^(-α) ∧
    (n:ℝ)^(1-p)*(M:ℝ)^(p-1)≤(n:ℝ)^(-α) ∧
    (1/(n:ℝ))≤(n:ℝ)^(-α) := by
  let M := adaptiveModeCutoff n p
  let α := adaptiveExponent p
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  obtain ⟨hM,_,hMlow,hMle,_,_⟩ := adaptive_cutoff_constraints n hn p hp hlarge hQlarge
  obtain ⟨_,hα1,_,hbal,_,_⟩ := adaptiveExponent_arithmetic p hp
  change α<1 at hα1
  change 1-p+α*(p-1)= -α at hbal
  change (n:ℝ)^α/8≤(M:ℝ) at hMlow
  change (M:ℝ)≤(n:ℝ)^α/4 at hMle
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  have hnα : 0<(n:ℝ)^α := Real.rpow_pos_of_pos hn0 _
  have hMle' : (M:ℝ)≤(n:ℝ)^α := by linarith
  refine ⟨?_,?_,?_⟩
  · rw [Real.rpow_neg hn0.le,← div_eq_mul_inv]
    apply (div_le_div_iff₀ hM0 hnα).2
    linarith
  · calc
      _ ≤ (n:ℝ)^(1-p)*((n:ℝ)^α)^(p-1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM0.le hMle' (by linarith))
          (Real.rpow_nonneg hn0.le _)
      _ = (n:ℝ)^(1-p+α*(p-1)) := by rw [Real.rpow_add hn0,Real.rpow_mul hn0.le]
      _ = _ := by rw [hbal]
  · rw [show 1/(n:ℝ)=(n:ℝ)^(-1:ℝ) by rw [Real.rpow_neg_one,one_div]]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)

#print axioms adaptiveExponent_arithmetic
#print axioms adaptive_cutoff_constraints
#print axioms adaptive_cutoff_terms
end SineSquareTail
