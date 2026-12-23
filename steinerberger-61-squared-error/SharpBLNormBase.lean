/- SPDX-License-Identifier: MIT -/
import SharpCenteredDecomposition
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Fourier SineSquareTail SineSharpPair

/-- The genuine sum-norm unit ball of real bounded, periodic Lipschitz
tests. G bounds the supremum norm, L bounds the Lipschitz seminorm. -/
def BLAdmissible (ψ : ℝ→ℝ) : Prop :=
  ∃ (G : ℝ) (L : NNReal), 0≤G ∧ G+(L:ℝ)≤1 ∧ Function.Periodic ψ 1 ∧
    LipschitzWith L ψ ∧ ∀ x, |ψ x|≤G

def actualBLTestError (n : ℕ) (ψ : ℝ→ℝ) : ℝ :=
  (n:ℝ)*(∫ x in (0:ℝ)..1,(centeredSine n x-rateLimit x)^2*ψ x)-
    (∫ x,ψ x ∂squareGridMeasure coeff)

def actualBLValues (n : ℕ) : Set ℝ := {r | ∃ ψ : ℝ→ℝ, BLAdmissible ψ ∧ r=|actualBLTestError n ψ|}

def actualBLNorm (n : ℕ) : ℝ := sSup (actualBLValues n)

def blScale (n : ℕ) : ℝ := (n:ℝ)/Real.log (n:ℝ)

theorem blScale_pos (n : ℕ) (hn : 2≤n) : 0<blScale n := by
  unfold blScale
  exact div_pos (by exact_mod_cast (show 0<n by omega)) (Real.log_pos (by exact_mod_cast (show 1<n by omega)))

theorem blAdmissible_unit (ψ : ℝ→ℝ) (hψ : BLAdmissible ψ) :
    Function.Periodic ψ 1 ∧ LipschitzWith 1 ψ ∧ ∀ x, |ψ x|≤1 := by
  obtain ⟨G,L,hG,hbudget,hp,hL,hb⟩ := hψ
  have hL1 : (L:ℝ)≤1 := by linarith
  have hG1 : G≤1 := by linarith [show 0≤(L:ℝ) from L.coe_nonneg]
  refine ⟨hp,LipschitzWith.of_dist_le_mul ?_,fun x=>(hb x).trans hG1⟩
  intro x y
  refine (hL.dist_le_mul x y).trans ?_
  exact mul_le_mul_of_nonneg_right (by simpa using hL1) dist_nonneg

theorem blAdmissible_zero : BLAdmissible (fun _ : ℝ=>0) := by
  refine ⟨0,0,le_rfl,by norm_num,fun _=>rfl,?_,fun _=>by simp⟩
  exact LipschitzWith.const _

theorem actualBLValues_nonempty (n : ℕ) : (actualBLValues n).Nonempty :=
  ⟨_,fun _=>0,blAdmissible_zero,rfl⟩

theorem centeredScaledTestError_eq_actual (n : ℕ) (ψ : ℝ→ℝ) (hψ : BLAdmissible ψ) :
    centeredScaledTestError n ψ=blScale n*actualBLTestError n ψ := by
  obtain ⟨hp,hL,hb⟩ := blAdmissible_unit ψ hψ
  exact centered_scaled_test_measure n ψ 1 zero_le_one hL.continuous.measurable hb

/-- Any genuine uniform scaled-error bound yields an upper bound on
the scaled supremum, and also boundedness of the unscaled norm. -/
theorem actualBLNorm_le_of_scaled_bound (n : ℕ) (hn : 2≤n) (U : ℝ)
    (hU : ∀ ψ : ℝ→ℝ, BLAdmissible ψ → |centeredScaledTestError n ψ|≤U) :
    BddAbove (actualBLValues n) ∧ blScale n*actualBLNorm n≤U := by
  have hs := blScale_pos n hn
  have hle : ∀ r∈actualBLValues n, r≤U/blScale n := by
    intro r hr
    obtain ⟨ψ,hψ,rfl⟩ := hr
    have hh := hU ψ hψ
    rw [centeredScaledTestError_eq_actual n ψ hψ,abs_mul,abs_of_pos hs] at hh
    exact (le_div_iff₀ hs).2 (by simpa only [mul_comm] using hh)
  refine ⟨⟨_,hle⟩,?_⟩
  have hsup := csSup_le (actualBLValues_nonempty n) hle
  unfold actualBLNorm
  exact (mul_le_mul_of_nonneg_left hsup hs.le).trans_eq (by field_simp)

theorem scaled_test_le_actualBLNorm (n : ℕ) (hn : 2≤n) (ψ : ℝ→ℝ) (hψ : BLAdmissible ψ)
    (hBdd : BddAbove (actualBLValues n)) :
    centeredScaledTestError n ψ ≤ blScale n*actualBLNorm n := by
  rw [centeredScaledTestError_eq_actual n ψ hψ]
  apply mul_le_mul_of_nonneg_left _ (blScale_pos n hn).le
  refine (le_abs_self _).trans ?_
  exact le_csSup hBdd ⟨ψ,hψ,rfl⟩

/-- Finite-grid cusp tests really belong to the sum-norm unit ball. -/
theorem normalizedGridTest_admissible (M : ℕ) : BLAdmissible (normalizedGridTest M) := by
  let G := (1/(2*((M:ℝ)+1)))/gridTestNorm M
  let L : NNReal := ⟨1/gridTestNorm M,by have h:=gridTestNorm_pos M; positivity⟩
  refine ⟨G,L,by dsimp [G]; positivity [gridTestNorm_pos M],(normalizedGridTest_BL_norm_budget M).le,
    normalizedGridTest_periodic M,?_,normalizedGridTest_abs_le M⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  exact normalizedGridTest_lip M x y

#print axioms actualBLNorm_le_of_scaled_bound
#print axioms scaled_test_le_actualBLNorm
#print axioms normalizedGridTest_admissible
end SineSharpLower
