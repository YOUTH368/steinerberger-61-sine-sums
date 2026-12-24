/- SPDX-License-Identifier: MIT -/
import MovingRingNormalizedSubquadratic
import MovingRingNormalizedSharpBL
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
namespace SineMovingRing

/-- The genuine normalized probability BL distance has sharp order n^(1-p) for
every real 1<p<2, simultaneously for standard sum and max BL budgets.
Constants are uniform over all B≥1 because G,L≤1 are separately imposed. -/
theorem normalizedSubquadraticBL_sharp_order (p : ℝ) (hp : 1<p) (hp2 : p<2) :
    IsProbabilityMeasure (atomPowerProbability p) ∧
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∃ N : ℕ, ∀ n≥N,
      IsProbabilityMeasure (finitePowerProbability n p) ∧
      ∀ B : ℝ, 1≤B → c*(n:ℝ)^(1-p)≤normalizedPowerBLNorm n p B ∧
        normalizedPowerBLNorm n p B≤C*(n:ℝ)^(1-p) := by
  obtain ⟨hAtom,c,hc,N,hlo⟩ := normalizedSubquadratic_lower p hp hp2
  obtain ⟨C,hC,N',hup⟩ := normalizedSubquadratic_upper p hp hp2
  refine ⟨hAtom,c,2*C,hc,by positivity,max N N',?_⟩
  intro n hn
  have hnN : N≤n := (le_max_left _ _).trans hn
  have hnN' : N'≤n := (le_max_right _ _).trans hn
  obtain ⟨hProb,ψ,hBψ,hLψ,hPer,hLower⟩ := hlo n hnN
  refine ⟨hProb,?_⟩
  intro B hB
  have hU (z : ℝ) (hz : z∈normalizedPowerBLValues n p B) :
      z≤(2*C)*(n:ℝ)^(1-p) := by
    obtain ⟨φ,G,L,hφ,hper,hG,hL,hG1,hL1,hBudget,hφB,hφL,rfl⟩ := hz
    have h := hup n hnN' φ hφ hper G L hG hL hφB hφL
    have hGL : G+L≤2 := by linarith
    have hcoef : C*(G+L)≤2*C := by
      simpa only [mul_comm C (2:ℝ)] using mul_le_mul_of_nonneg_left hGL hC.le
    exact h.trans (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hBdd : BddAbove (normalizedPowerBLValues n p B) := ⟨_,hU⟩
  have hψLip : LipschitzWith (1/2:NNReal) ψ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa only [Real.dist_eq,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using hLψ x y
  let z := |(∫ x,ψ x ∂finitePowerProbability n p)-(∫ x,ψ x ∂atomPowerProbability p)|
  have hz : z∈normalizedPowerBLValues n p B := by
    refine ⟨ψ,1/4,1/2,hψLip.continuous.measurable,hPer,by norm_num,by norm_num,
      by norm_num,by norm_num,by linarith,hBψ,hLψ,rfl⟩
  refine ⟨?_,?_⟩
  · exact (hLower.trans (le_abs_self _)).trans (le_csSup hBdd hz)
  · exact csSup_le (normalizedPowerBLValues_nonempty n p B (by linarith)) hU

#print axioms normalizedSubquadraticBL_sharp_order
end SineMovingRing
