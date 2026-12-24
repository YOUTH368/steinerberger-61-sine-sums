/- SPDX-License-Identifier: MIT -/
import SharpActualSuperquadraticBLFunctional
import MovingRingActualLower
set_option warningAsError true
noncomputable section
open MeasureTheory Set
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

/-- The true actual periodic sum-budget BL test supremum has sharp order 1/n
for every real p>2, with no analytical side premise. -/
theorem actualGeneralPBLNorm_superquadratic_two_sided (p : ℝ) (hp : 2<p) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n≥N,
      2≤n ∧ BddAbove (actualGeneralPBLValues n p) ∧
      c/(n:ℝ)≤ actualGeneralPBLNorm n p ∧
      actualGeneralPBLNorm n p≤ sharpSuperquadraticRateConst p*(n:ℝ)⁻¹ := by
  obtain ⟨c,hc,N,hN⟩ := SineMovingRing.movingRing_actual_BL_lower p (by linarith)
  refine ⟨c,hc,N+2,?_⟩
  intro n hn
  have hn2 : 2≤n := by omega
  obtain ⟨hBdd,hUpper⟩ := actualGeneralPBLNorm_superquadratic_upper n hn2 p hp
  obtain ⟨ψ,hb,hLip,hper,hLower⟩ := hN n (by omega)
  have hψ : Measurable ψ := by
    apply Continuous.measurable
    apply (LipschitzWith.continuous (K:=1) ?_)
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
    exact (hLip x y).trans (by linarith [abs_nonneg (x-y)])
  let z := |(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredSine n x-rateLimit x|^p)-
      ∑' r : RationalCyclePoint,actualRationalTestMass p ψ r|
  have hz : z∈actualGeneralPBLValues n p :=
    ⟨ψ,1/4,1/2,hψ,hper,by norm_num,by norm_num,by norm_num,hb,hLip,rfl⟩
  exact ⟨hn2,hBdd,hLower.trans ((le_abs_self _).trans (le_csSup hBdd hz)),hUpper⟩

#print axioms actualGeneralPBLNorm_superquadratic_two_sided
end SineSquareTail
