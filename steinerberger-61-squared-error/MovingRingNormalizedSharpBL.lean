/- SPDX-License-Identifier: MIT -/
import MovingRingNormalizedUpperTransfer
import SharpActualSuperquadraticRateClosed
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
namespace SineMovingRing
open SineSquareTail

/-- Closed actual normalized probability measure upper in the p>2 range.
The sole prior interface (the raw actual rate) is explicitly discharged. -/
theorem normalizedPowerMeasure_upper (p : ℝ) (hp : 2<p) :
    ∃ B : ℝ, 0<B ∧ ∃ N : ℕ, ∀ n≥N, ∀ ψ : ℝ→ℝ, Measurable ψ →
      Function.Periodic ψ 1 → ∀ G L : ℝ, 0≤G → 0≤L →
      (∀ x,|ψ x|≤G) → (∀ x y,|ψ x-ψ y|≤L*|x-y|) →
      |(∫ x,ψ x ∂finitePowerProbability n p)-(∫ x,ψ x ∂atomPowerProbability p)|
        ≤B*(G+L)/(n:ℝ) := by
  have hC := sharpSuperquadraticRateConst_nonneg p hp
  apply normalizedPowerMeasure_upper_of_raw p (by linarith) (sharpSuperquadraticRateConst p+1)
    (by linarith)
  intro n hn ψ hψ hper G L hG hL hb hLip
  rw [actualFiniteTest_interval,actualAtomTest]
  have h := sharpActualSuperquadraticRate n hn p hp ψ hψ hper G L hG hL hb hLip
  refine h.trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
    (by positivity)

/-- The standard periodic real BL test family for normalized probability
measures. Budget B=1 is the sum norm, B=2 the max norm (both have G,L≤1). -/
def normalizedPowerBLValues (n : ℕ) (p B : ℝ) : Set ℝ :=
  {z | ∃ (ψ : ℝ→ℝ) (G L : ℝ), Measurable ψ ∧ Function.Periodic ψ 1 ∧
    0≤G ∧ 0≤L ∧ G≤1 ∧ L≤1 ∧ G+L≤B ∧
    (∀ x,|ψ x|≤G) ∧ (∀ x y,|ψ x-ψ y|≤L*|x-y|) ∧
    z=|(∫ x,ψ x ∂finitePowerProbability n p)-(∫ x,ψ x ∂atomPowerProbability p)|}

def normalizedPowerBLNorm (n : ℕ) (p B : ℝ) : ℝ :=
  sSup (normalizedPowerBLValues n p B)

theorem normalizedPowerBLValues_nonempty (n : ℕ) (p B : ℝ) (hB : 0≤B) :
    (normalizedPowerBLValues n p B).Nonempty := by
  refine ⟨0,?_⟩
  refine ⟨fun _=>0,0,0,measurable_const,by intro; rfl,le_rfl,le_rfl,
    zero_le_one,zero_le_one,by simpa using hB,by intro; simp,by intros; simp,?_⟩
  simp

/-- The genuine normalized probability BL distance has sharp order 1/n for
every real p>2, simultaneously for standard sum and max BL budgets.
Constants are uniform over all B≥1 because G,L≤1 are separately imposed. -/
theorem normalizedPowerBL_sharp_order (p : ℝ) (hp : 2<p) :
    IsProbabilityMeasure (atomPowerProbability p) ∧
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∃ N : ℕ, ∀ n≥N,
      IsProbabilityMeasure (finitePowerProbability n p) ∧
      ∀ B : ℝ, 1≤B → c/(n:ℝ)≤normalizedPowerBLNorm n p B ∧
        normalizedPowerBLNorm n p B≤C/(n:ℝ) := by
  obtain ⟨hAtom,c,hc,N,hlo⟩ := normalizedPowerMeasure_BL_lower p (by linarith)
  obtain ⟨C,hC,N',hup⟩ := normalizedPowerMeasure_upper p hp
  refine ⟨hAtom,c,2*C,hc,by positivity,max N N',?_⟩
  intro n hn
  have hnN : N≤n := (le_max_left _ _).trans hn
  have hnN' : N'≤n := (le_max_right _ _).trans hn
  obtain ⟨hProb,ψ,hBψ,hLψ,hPer,hLower⟩ := hlo n hnN
  refine ⟨hProb,?_⟩
  intro B hB
  have hU (z : ℝ) (hz : z∈normalizedPowerBLValues n p B) :
      z≤(2*C)/(n:ℝ) := by
    obtain ⟨φ,G,L,hφ,hper,hG,hL,hG1,hL1,hBudget,hφB,hφL,rfl⟩ := hz
    have h := hup n hnN' φ hφ hper G L hG hL hφB hφL
    have hGL : G+L≤2 := by linarith
    have hcoef : C*(G+L)≤2*C := by
      simpa only [mul_comm C (2:ℝ)] using mul_le_mul_of_nonneg_left hGL hC.le
    exact h.trans (div_le_div_of_nonneg_right hcoef (Nat.cast_nonneg _))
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

#print axioms normalizedPowerMeasure_upper
#print axioms normalizedPowerBL_sharp_order
end SineMovingRing
