/- SPDX-License-Identifier: MIT -/
import SharpBLLimitClosed
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set intervalIntegral Finset
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Fourier SineSquareTail SineSharpPair

/-- Actual masses of the finite squared-error measure and rational-grid
atomic limit. -/
def actualSquareMass (n : ℕ) : ℝ :=
  (n:ℝ)*(∫ x in (0:ℝ)..1,(centeredSine n x-rateLimit x)^2)

def actualSquareTargetMass : ℝ :=
  ∫ _ : ℝ, (1:ℝ) ∂squareGridMeasure coeff

theorem actualSquareMass_finite_error (n : ℕ) (hn : 0<n) :
    |actualSquareMass n-centeredSquareConstant|≤2/(Real.pi^2*(n:ℝ)) :=
  centeredSquare_finite_error n hn

theorem actualSquareMass_tendsto : Tendsto actualSquareMass atTop (𝓝 centeredSquareConstant) := by
  have hz : Tendsto (fun n : ℕ=>2/(Real.pi^2*(n:ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show 0<Real.pi^2 by positivity))
    simpa only [Function.comp_def] using h
  have hbound : ∀ᶠ n : ℕ in atTop, ‖actualSquareMass n-centeredSquareConstant‖≤2/(Real.pi^2*(n:ℝ)) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    rw [Real.norm_eq_abs]
    exact actualSquareMass_finite_error n (by omega)
  have h := squeeze_zero_norm' hbound hz
  convert h.add (tendsto_const_nhds (x:=centeredSquareConstant)) using 1
  · funext n
    simp
  · simp

theorem actualSquareTargetMass_eq_eval :
    actualSquareTargetMass=squareGridEval coeff (fun _=>1) :=
  squareGridMeasure_integral coeff sharp_coeff_nonneg coeff_hasSum.summable _ 1 zero_le_one (fun _=>by norm_num)

theorem actualSquareTargetMass_pos : 0<actualSquareTargetMass := by
  rw [actualSquareTargetMass_eq_eval]
  unfold squareGridEval
  let f := fun z : ℕ×ℕ => squareGridWeight coeff z *
    ∑ _r∈Finset.range ((z.1+1).gcd (z.2+1)),(1:ℝ)
  have hs : Summable f := squareGridEval_summable coeff sharp_coeff_nonneg coeff_hasSum.summable
    (fun _=>1) 1 zero_le_one (fun _=>by norm_num)
  have hfn (z : ℕ×ℕ) : 0≤f z := by
    unfold f
    exact mul_nonneg (squareGridWeight_nonneg coeff sharp_coeff_nonneg z) (Finset.sum_nonneg (fun _ _=>zero_le_one))
  have hf0 : 0<f (0,0) := by
    have hc : 0<coeff 0 := by unfold coeff; norm_num; positivity
    unfold f squareGridWeight
    simp only [Nat.zero_add,Nat.gcd_self,Finset.range_one,Finset.sum_singleton,mul_one,max_self]
    norm_num
    positivity
  exact hf0.trans_le (hs.le_tsum (0,0) (fun z _=>hfn z))

/-- Target mass is exactly the previously computed positive L² coefficient,
not an independently fitted normalization constant. -/
theorem actualSquareTargetMass_eq_constant :
    actualSquareTargetMass=centeredSquareConstant := by
  have hE (n : ℕ) (hn : 2≤n) : |actualSquareMass n-actualSquareTargetMass|≤
      (4/(n:ℝ))*(2/Real.pi)^2 := by
    have h := actual_sharp_test_upper n hn (fun _=>1) measurable_const (fun _=>rfl) 1 0
      zero_le_one le_rfl (fun _=>by norm_num) (fun _ _=>by norm_num)
    rw [← actualSquareTargetMass_eq_eval] at h
    simpa only [actualSquareMass,mul_one,zero_mul,add_zero] using h
  have hz : Tendsto (fun n : ℕ=>(4/(n:ℝ))*(2/Real.pi)^2) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x:=(4:ℝ))).div_atTop tendsto_natCast_atTop_atTop
    simpa only [zero_mul] using h.mul_const ((2/Real.pi)^2)
  have hbound : ∀ᶠ n : ℕ in atTop, ‖actualSquareMass n-actualSquareTargetMass‖≤(4/(n:ℝ))*(2/Real.pi)^2 := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    simpa only [Real.norm_eq_abs] using hE n hn
  have h := squeeze_zero_norm' hbound hz
  have hlim : Tendsto actualSquareMass atTop (𝓝 actualSquareTargetMass) := by
    convert h.add (tendsto_const_nhds (x:=actualSquareTargetMass)) using 1
    · funext n
      simp
    · simp
  exact tendsto_nhds_unique hlim actualSquareMass_tendsto

theorem centeredSquareConstant_pos_actual : 0<centeredSquareConstant := by
  rw [← actualSquareTargetMass_eq_constant]
  exact actualSquareTargetMass_pos

theorem actualSquareMass_eventually_pos : ∀ᶠ n : ℕ in atTop, 0<actualSquareMass n :=
  actualSquareMass_tendsto.eventually_const_lt centeredSquareConstant_pos_actual

theorem actualSquareTarget_integral_abs_le_mass (ψ : ℝ→ℝ) (hb : ∀ x, |ψ x|≤1) :
    |∫ x,ψ x ∂squareGridMeasure coeff|≤centeredSquareConstant := by
  let : IsFiniteMeasure (squareGridMeasure coeff) := squareGridMeasure_finite coeff sharp_coeff_nonneg coeff_hasSum.summable
  have h := norm_integral_le_of_norm_le_const (μ:=squareGridMeasure coeff) (f:=ψ) (C:=1)
    (Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs] using hb x)
  rw [Real.norm_eq_abs,one_mul] at h
  have hm : actualSquareTargetMass=(squareGridMeasure coeff).real univ := by
    unfold actualSquareTargetMass
    rw [MeasureTheory.integral_const,smul_eq_mul,mul_one]
  rw [← hm,actualSquareTargetMass_eq_constant] at h
  exact h

#print axioms actualSquareMass_tendsto
#print axioms actualSquareTargetMass_eq_constant
#print axioms centeredSquareConstant_pos_actual
#print axioms actualSquareMass_eventually_pos
#print axioms actualSquareTarget_integral_abs_le_mass
end SineSharpLower
