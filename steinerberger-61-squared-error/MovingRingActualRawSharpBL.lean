/- SPDX-License-Identifier: MIT -/
import MovingRingActualProbabilityMeasures
import SharpActualSuperquadraticRateClosed
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SineMovingRing
open SineSquareTail

theorem actualFinitePowerMeasure_finite (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 1<p) :
    IsFiniteMeasure (actualFinitePowerMeasure n p) := by
  refine ⟨?_⟩
  rw [actualFinitePowerMeasure_univ n hn p hp]
  exact ENNReal.ofReal_lt_top

theorem actualAtomPowerMeasure_finite (p : ℝ) (hp : 1<p) :
    IsFiniteMeasure (actualAtomPowerMeasure p) := by
  refine ⟨?_⟩
  rw [actualAtomPowerMeasure_univ p hp]
  exact ENNReal.ofReal_lt_top

theorem actualRawPowerMeasure_upper (p : ℝ) (hp : 2<p) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 2≤n → ∀ ψ : ℝ→ℝ, Measurable ψ →
      Function.Periodic ψ 1 → ∀ G L : ℝ, 0≤G → 0≤L →
      (∀ x,|ψ x|≤G) → (∀ x y,|ψ x-ψ y|≤L*|x-y|) →
      |(∫ x,ψ x ∂actualFinitePowerMeasure n p)-(∫ x,ψ x ∂actualAtomPowerMeasure p)|
        ≤C*(G+L)/(n:ℝ) := by
  have hC := sharpSuperquadraticRateConst_nonneg p hp
  refine ⟨sharpSuperquadraticRateConst p+1,by linarith,?_⟩
  intro n hn ψ hψ hper G L hG hL hb hLip
  rw [actualFinitePowerMeasure_integral n hn p (by linarith) ψ,
    actualAtomPowerMeasure_integral p ψ,actualFiniteTest_interval,actualAtomTest]
  have h := sharpActualSuperquadraticRate n hn p hp ψ hψ hper G L hG hL hb hLip
  refine h.trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
    (by positivity)

theorem actualRawPowerMeasure_BL_lower (p : ℝ) (hp : 1<p) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n≥N, ∃ ψ : ℝ→ℝ,
      (∀ x,|ψ x|≤(1/4:ℝ)) ∧
      (∀ x y,|ψ x-ψ y|≤(1/2:ℝ)*|x-y|) ∧ Function.Periodic ψ 1 ∧
      c/(n:ℝ)≤ (∫ x,ψ x ∂actualFinitePowerMeasure n p)-
        (∫ x,ψ x ∂actualAtomPowerMeasure p) := by
  obtain ⟨c,hc,N,h⟩ := movingRing_actual_BL_lower p hp
  refine ⟨c,hc,N+2,?_⟩
  intro n hn
  have hn2 : 2≤n := by omega
  obtain ⟨ψ,hB,hL,hP,hlower⟩ := h n (by omega)
  refine ⟨ψ,hB,hL,hP,?_⟩
  rw [actualFinitePowerMeasure_integral n hn2 p hp ψ,actualAtomPowerMeasure_integral p ψ,
    actualFiniteTest_interval,actualAtomTest]
  exact hlower

/-- A periodic real BL test family of genuine finite measures. B=1 is
the conventional sum budget, B=2 the max budget. -/
def powerMeasureBLValues (μ ν : Measure ℝ) (B : ℝ) : Set ℝ :=
  {z | ∃ (ψ : ℝ→ℝ) (G L : ℝ), Measurable ψ ∧ Function.Periodic ψ 1 ∧
    0≤G ∧ 0≤L ∧ G≤1 ∧ L≤1 ∧ G+L≤B ∧
    (∀ x,|ψ x|≤G) ∧ (∀ x y,|ψ x-ψ y|≤L*|x-y|) ∧
    z=|(∫ x,ψ x ∂μ)-(∫ x,ψ x ∂ν)|}

def powerMeasureBLNorm (μ ν : Measure ℝ) (B : ℝ) : ℝ :=
  sSup (powerMeasureBLValues μ ν B)

theorem powerMeasureBLValues_nonempty (μ ν : Measure ℝ) (B : ℝ) (hB : 0≤B) :
    (powerMeasureBLValues μ ν B).Nonempty := by
  refine ⟨0,?_⟩
  refine ⟨fun _=>0,0,0,measurable_const,by intro; rfl,le_rfl,le_rfl,
    zero_le_one,zero_le_one,by simpa using hB,by intro; simp,by intros; simp,?_⟩
  simp

/-- The genuine raw p-error measure BL distance is sharp order 1/n for
every p>2, in either standard real periodic BL convention. -/
theorem actualRawPowerBL_sharp_order (p : ℝ) (hp : 2<p) :
    IsFiniteMeasure (actualAtomPowerMeasure p) ∧
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∃ N : ℕ, ∀ n≥N,
      IsFiniteMeasure (actualFinitePowerMeasure n p) ∧
      ∀ B : ℝ, 1≤B →
      c/(n:ℝ)≤powerMeasureBLNorm (actualFinitePowerMeasure n p) (actualAtomPowerMeasure p) B ∧
      powerMeasureBLNorm (actualFinitePowerMeasure n p) (actualAtomPowerMeasure p) B≤C/(n:ℝ) := by
  have hp1 : 1<p := by linarith
  obtain ⟨c,hc,N,hlo⟩ := actualRawPowerMeasure_BL_lower p hp1
  obtain ⟨C,hC,hup⟩ := actualRawPowerMeasure_upper p hp
  refine ⟨actualAtomPowerMeasure_finite p hp1,c,2*C,hc,by positivity,N+2,?_⟩
  intro n hn
  have hn2 : 2≤n := by omega
  have hnN : N≤n := by omega
  obtain ⟨ψ,hBψ,hLψ,hPer,hLower⟩ := hlo n hnN
  refine ⟨actualFinitePowerMeasure_finite n hn2 p hp1,?_⟩
  intro B hB
  have hU (z : ℝ) (hz : z∈powerMeasureBLValues (actualFinitePowerMeasure n p) (actualAtomPowerMeasure p) B) :
      z≤(2*C)/(n:ℝ) := by
    obtain ⟨φ,G,L,hφ,hper,hG,hL,hG1,hL1,hBudget,hφB,hφL,rfl⟩ := hz
    have h := hup n hn2 φ hφ hper G L hG hL hφB hφL
    have hGL : G+L≤2 := by linarith
    have hcoef : C*(G+L)≤2*C := by
      simpa only [mul_comm C (2:ℝ)] using mul_le_mul_of_nonneg_left hGL hC.le
    exact h.trans (div_le_div_of_nonneg_right hcoef (Nat.cast_nonneg _))
  have hBdd : BddAbove (powerMeasureBLValues (actualFinitePowerMeasure n p) (actualAtomPowerMeasure p) B) := ⟨_,hU⟩
  have hψLip : LipschitzWith (1/2:NNReal) ψ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa only [Real.dist_eq,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using hLψ x y
  let z := |(∫ x,ψ x ∂actualFinitePowerMeasure n p)-(∫ x,ψ x ∂actualAtomPowerMeasure p)|
  have hz : z∈powerMeasureBLValues (actualFinitePowerMeasure n p) (actualAtomPowerMeasure p) B := by
    refine ⟨ψ,1/4,1/2,hψLip.continuous.measurable,hPer,by norm_num,by norm_num,
      by norm_num,by norm_num,by linarith,hBψ,hLψ,rfl⟩
  refine ⟨?_,?_⟩
  · exact (hLower.trans (le_abs_self _)).trans (le_csSup hBdd hz)
  · exact csSup_le (powerMeasureBLValues_nonempty _ _ B (by linarith)) hU

#print axioms actualFinitePowerMeasure_finite
#print axioms actualAtomPowerMeasure_finite
#print axioms actualRawPowerMeasure_upper
#print axioms actualRawPowerMeasure_BL_lower
#print axioms actualRawPowerBL_sharp_order
end SineMovingRing
