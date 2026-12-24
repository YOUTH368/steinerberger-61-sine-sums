/- SPDX-License-Identifier: MIT -/
import SharpActualSuperquadraticRateClosed
set_option warningAsError true
noncomputable section
open MeasureTheory Set
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

/-- Supremum of actual periodic BL test discrepancy values with the sum-budget unit ball.
This is a tested functional, not a claim equating it with a particular measure-space API. -/
def actualGeneralPBLValues (n : ℕ) (p : ℝ) : Set ℝ :=
  {z | ∃ (ψ : ℝ→ℝ) (G L : ℝ), Measurable ψ ∧ Function.Periodic ψ 1 ∧
    0≤G ∧ 0≤L ∧ G+L≤1 ∧ (∀ x,|ψ x|≤G) ∧
    (∀ x y,|ψ x-ψ y|≤L*|x-y|) ∧
    z=|(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredSine n x-rateLimit x|^p)-
      ∑' r : RationalCyclePoint,actualRationalTestMass p ψ r|}

def actualGeneralPBLNorm (n : ℕ) (p : ℝ) : ℝ := sSup (actualGeneralPBLValues n p)

theorem actualGeneralPBLValues_nonempty (n : ℕ) (p : ℝ) :
    (actualGeneralPBLValues n p).Nonempty := by
  classical
  let ψ : ℝ→ℝ := fun _=>0
  let z : ℝ := |(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredSine n x-rateLimit x|^p)-
      ∑' r : RationalCyclePoint,actualRationalTestMass p ψ r|
  refine ⟨z,ψ,0,0,measurable_const,?_,by norm_num,by norm_num,by norm_num,?_,?_,rfl⟩
  · intro x
    rfl
  · intro x
    simp [ψ]
  · intro x y
    simp [ψ]

theorem actualGeneralPBLNorm_superquadratic_upper (n : ℕ) (hn : 2≤n)
    (p : ℝ) (hp : 2<p) :
    BddAbove (actualGeneralPBLValues n p) ∧
    actualGeneralPBLNorm n p≤ sharpSuperquadraticRateConst p*(n:ℝ)⁻¹ := by
  have hC := sharpSuperquadraticRateConst_nonneg p hp
  have hval (z : ℝ) (hz : z∈actualGeneralPBLValues n p) :
      z≤ sharpSuperquadraticRateConst p*(n:ℝ)⁻¹ := by
    obtain ⟨ψ,G,L,hψ,hper,hG,hL,hGL,hb,hLip,rfl⟩ := hz
    refine (sharpActualSuperquadraticRate n hn p hp ψ hψ hper G L hG hL hb hLip).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGL hC)
      (by positivity : 0≤(n:ℝ)⁻¹)).trans_eq (by ring)
  exact ⟨⟨_,hval⟩,csSup_le (actualGeneralPBLValues_nonempty n p) hval⟩

#print axioms actualGeneralPBLValues_nonempty
#print axioms actualGeneralPBLNorm_superquadratic_upper
end SineSquareTail
