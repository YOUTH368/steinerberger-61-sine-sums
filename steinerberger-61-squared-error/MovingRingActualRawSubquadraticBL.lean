/- SPDX-License-Identifier: MIT -/
import MovingRingNormalizedSubquadratic
import MovingRingActualRawSharpBL
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
namespace SineMovingRing
open SineSquareTail SineSharpLower

theorem actualRawSubquadraticMeasure_upper (p : ℝ) (hp : 1<p) (hp2 : p<2) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 2≤n → ∀ ψ : ℝ→ℝ, Measurable ψ →
      Function.Periodic ψ 1 → ∀ G L : ℝ, 0≤G → 0≤L →
      (∀ x,|ψ x|≤G) → (∀ x y,|ψ x-ψ y|≤L*|x-y|) →
      |(∫ x,ψ x ∂actualFinitePowerMeasure n p)-(∫ x,ψ x ∂actualAtomPowerMeasure p)|
        ≤C*(G+L)*(n:ℝ)^(1-p) := by
  have hC := sharpSubquadraticRateConst_nonneg p hp
  refine ⟨sharpSubquadraticRateConst p+1,by linarith,?_⟩
  intro n hn ψ hψ hper G L hG hL hb hLip
  rw [actualFinitePowerMeasure_integral n hn p hp ψ,actualAtomPowerMeasure_integral p ψ]
  exact (actualSubquadratic_raw_upper p hp hp2 n hn ψ hψ hper G L hG hL hb hLip).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) (by positivity))

theorem actualRawSubquadraticMeasure_lower (p : ℝ) (hp : 1<p) (hp2 : p<2) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n≥N, ∃ ψ : ℝ→ℝ,
      (∀ x,|ψ x|≤(1/4:ℝ)) ∧
      (∀ x y,|ψ x-ψ y|≤(1/2:ℝ)*|x-y|) ∧ Function.Periodic ψ 1 ∧
      c*(n:ℝ)^(1-p)≤ (∫ x,ψ x ∂actualFinitePowerMeasure n p)-
        (∫ x,ψ x ∂actualAtomPowerMeasure p) := by
  obtain ⟨α,hα,hα1,hgain⟩ := SharpGrouping.tentScale_exists p (tentRingLowerConstant p)
    (sharpTentErrorConst p) hp hp2 (tentRingLowerConstant_pos p) (sharpTentErrorConst_nonneg p hp)
  let c := tentRingLowerConstant p*α^(2-p)-sharpTentErrorConst p*α
  have hc : 0<c := hgain
  obtain ⟨N,hN⟩ := exists_nat_ge (max 2 (40/α))
  refine ⟨c/2,by positivity,N,?_⟩
  intro n hn
  have hnR : (N:ℝ)≤n := by exact_mod_cast hn
  have hn2 : 2≤n := by
    exact_mod_cast (show (2:ℝ)≤n from (le_max_left _ _).trans (hN.trans hnR))
  have hnlarge : 40/α≤(n:ℝ) := (le_max_right _ _).trans (hN.trans hnR)
  let θ := movingRing α
  let ψ (x : ℝ) := θ x/2
  obtain ⟨hB,hL,hPer⟩ := movingRing_half_test_bounds α hα.le hα1
  refine ⟨ψ,hB,hL,hPer,?_⟩
  have hRaw : c*(n:ℝ)^(1-p)≤actualFiniteTest n p θ-actualAtomTest p θ :=
    actualSubquadratic_fixed_scale_raw_lower p hp hp2 α hα hα1 n hn2 hnlarge
  have hI : actualFiniteTest n p ψ=(1/2:ℝ)*actualFiniteTest n p θ := by
    unfold actualFiniteTest
    have he : (fun x=>ψ x*|Stein61Fourier.centeredSine n x-Stein61Rate.rateLimit x|^p)=
        (fun x=>(1/2:ℝ)*(θ x*|Stein61Fourier.centeredSine n x-Stein61Rate.rateLimit x|^p)) := by
      funext x
      unfold ψ
      ring
    rw [he,integral_const_mul]
    ring
  have hT : actualAtomTest p ψ=(1/2:ℝ)*actualAtomTest p θ := by
    unfold actualAtomTest
    rw [←tsum_mul_left]
    apply tsum_congr
    intro r
    unfold actualRationalTestMass ψ
    ring
  rw [actualFinitePowerMeasure_integral n hn2 p hp ψ,actualAtomPowerMeasure_integral p ψ,hI,hT]
  calc
    _=(1/2:ℝ)*(c*(n:ℝ)^(1-p)) := by ring
    _≤(1/2:ℝ)*(actualFiniteTest n p θ-actualAtomTest p θ) := mul_le_mul_of_nonneg_left hRaw (by norm_num)
    _=_ := by ring

/-- The genuine raw p-error measure BL distance is sharp order n^(1-p) for
every 1<p<2, in either standard real periodic BL convention. -/
theorem actualRawSubquadraticBL_sharp_order (p : ℝ) (hp : 1<p) (hp2 : p<2) :
    IsFiniteMeasure (actualAtomPowerMeasure p) ∧
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∃ N : ℕ, ∀ n≥N,
      IsFiniteMeasure (actualFinitePowerMeasure n p) ∧
      ∀ B : ℝ, 1≤B →
      c*(n:ℝ)^(1-p)≤powerMeasureBLNorm (actualFinitePowerMeasure n p) (actualAtomPowerMeasure p) B ∧
      powerMeasureBLNorm (actualFinitePowerMeasure n p) (actualAtomPowerMeasure p) B≤C*(n:ℝ)^(1-p) := by
  obtain ⟨c,hc,N,hlo⟩ := actualRawSubquadraticMeasure_lower p hp hp2
  obtain ⟨C,hC,hup⟩ := actualRawSubquadraticMeasure_upper p hp hp2
  refine ⟨actualAtomPowerMeasure_finite p hp,c,2*C,hc,by positivity,N+2,?_⟩
  intro n hn
  have hn2 : 2≤n := by omega
  have hnN : N≤n := by omega
  obtain ⟨ψ,hBψ,hLψ,hPer,hLower⟩ := hlo n hnN
  refine ⟨actualFinitePowerMeasure_finite n hn2 p hp,?_⟩
  intro B hB
  have hU (z : ℝ) (hz : z∈powerMeasureBLValues (actualFinitePowerMeasure n p) (actualAtomPowerMeasure p) B) :
      z≤(2*C)*(n:ℝ)^(1-p) := by
    obtain ⟨φ,G,L,hφ,hper,hG,hL,hG1,hL1,hBudget,hφB,hφL,rfl⟩ := hz
    have h := hup n hn2 φ hφ hper G L hG hL hφB hφL
    have hGL : G+L≤2 := by linarith
    have hcoef : C*(G+L)≤2*C := by
      simpa only [mul_comm C (2:ℝ)] using mul_le_mul_of_nonneg_left hGL hC.le
    exact h.trans (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (Nat.cast_nonneg _) _))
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

#print axioms actualRawSubquadraticMeasure_upper
#print axioms actualRawSubquadraticMeasure_lower
#print axioms actualRawSubquadraticBL_sharp_order
end SineMovingRing
