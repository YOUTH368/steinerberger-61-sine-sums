/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
set_option warningAsError true
noncomputable section
open Filter
open scoped Topology BigOperators
namespace SineSharpLower

def abelCosHarmonic (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, Real.cos (2*Real.pi*x*((i+1:ℕ):ℝ))/((i+1:ℕ):ℝ)

def abelW (n : ℕ) : ℝ := 1/((n:ℝ)+1)
def abelU (n : ℕ) (x : ℝ) : ℝ := Real.sin ((2*(n:ℝ)+1)*Real.pi*x)

theorem abelW_pos (n : ℕ) : 0<abelW n := by unfold abelW; positivity

theorem abelW_diff (n : ℕ) : abelW n-abelW (n+1)=abelW n*abelW (n+1) := by
  unfold abelW
  push_cast
  have hn : (0:ℝ)≤n := Nat.cast_nonneg _
  field_simp
  ring

theorem abelW_antitone : Antitone abelW := by
  intro a b hab
  unfold abelW
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.succ_le_succ hab

theorem abelW_tendsto : Tendsto abelW atTop (𝓝 0) := by
  unfold abelW
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

theorem abelU_abs (n : ℕ) (x : ℝ) : |abelU n x|≤1 := Real.abs_sin_le_one _

theorem abelU_step (n : ℕ) (x : ℝ) :
    abelU (n+1) x-abelU n x = 2*Real.sin (Real.pi*x)*Real.cos (2*Real.pi*x*((n:ℝ)+1)) := by
  unfold abelU
  push_cast
  rw [show (2*((n:ℝ)+1)+1)*Real.pi*x=2*Real.pi*x*((n:ℝ)+1)+Real.pi*x by ring,
      show (2*(n:ℝ)+1)*Real.pi*x=2*Real.pi*x*((n:ℝ)+1)-Real.pi*x by ring,
      Real.sin_add,Real.sin_sub]
  ring

theorem abelCosHarmonic_step (n : ℕ) (x : ℝ) :
    abelCosHarmonic (n+1) x-abelCosHarmonic n x =
      abelW n*Real.cos (2*Real.pi*x*((n:ℝ)+1)) := by
  unfold abelCosHarmonic abelW
  rw [Finset.sum_range_succ,add_sub_cancel_left]
  push_cast
  ring

/-- Exact finite first Abel step, with one endpoint and a weighted sine remainder. -/
theorem scalar_abel_finite (n m : ℕ) (x : ℝ) :
    2*Real.sin (Real.pi*x)*(abelCosHarmonic (n+m) x-abelCosHarmonic n x) =
    abelW (n+m)*abelU (n+m) x-abelW n*abelU n x+
      ∑ i∈Finset.range m, abelW (n+i)*abelW (n+i+1)*abelU (n+i+1) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ,Nat.succ_eq_add_one,Finset.sum_range_succ]
    have h := abelCosHarmonic_step (n+m) x
    have hu := abelU_step (n+m) x
    have hw := abelW_diff (n+m)
    have hh : 2*Real.sin (Real.pi*x)*(abelCosHarmonic (n+m+1) x-abelCosHarmonic (n+m) x)
      = abelW (n+m)*(abelU (n+m+1) x-abelU (n+m) x) := by rw [h,hu]; ring
    rw [show abelCosHarmonic (n+m+1) x-abelCosHarmonic n x =
      (abelCosHarmonic (n+m+1) x-abelCosHarmonic (n+m) x)+(abelCosHarmonic (n+m) x-abelCosHarmonic n x) by ring,
      mul_add,hh,ih]
    nlinarith [congrArg (fun y : ℝ => y*abelU (n+m+1) x) hw]


#print axioms scalar_abel_finite
end SineSharpLower
