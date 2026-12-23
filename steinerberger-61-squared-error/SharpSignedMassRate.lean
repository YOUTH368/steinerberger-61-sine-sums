/- SPDX-License-Identifier: MIT -/
import SharpSignedGroupedStrict
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail SineSharpPair

def signedSquareFiniteMass (b : ℕ→ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)*(∫ x in (0:ℝ)..1,(signedTailError b n x)^2)

/-- Quantitative total mass convergence for arbitrary signed abs-summable
coefficients. No logarithmic moment is necessary for this scalar bound. -/
theorem signedSquareFiniteMass_error (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (n : ℕ) (hn : 2≤n) :
    |signedSquareFiniteMass b n-signedGroupedTotalMass b|≤
      (4/(n:ℝ))*(∑' i,|b i|)^2 := by
  let ψ : ℝ→ℝ := fun _=>1
  let A := 4/Real.log (n:ℝ)
  have hlog : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hA : 0≤A := by dsimp [A]; positivity
  have hS := (signed_centered_scaled_test_eq_tsum b hb n ψ measurable_const 1 zero_le_one (fun _=>by norm_num)).1
  have he := (signed_centered_scaled_test_eq_tsum b hb n ψ measurable_const 1 zero_le_one (fun _=>by norm_num)).2
  have hraw (z : ℕ×ℕ) : |rawPairTestError n ψ z|≤4/(n:ℝ) := by
    have h := actual_all_pair_test n (z.1+1) (z.2+1) hn (Nat.succ_pos _) (Nat.succ_pos _)
      ψ measurable_const (fun _=>rfl) 1 0 zero_le_one le_rfl (fun _=>by norm_num) (fun _ _=>by norm_num)
    simpa only [rawPairTestError,Nat.cast_succ,mul_one,zero_mul,add_zero] using h
  let D := fun z : ℕ×ℕ=>A*|b z.1| * |b z.2|
  have hD (z : ℕ×ℕ) : |signedScaledAllPair b n ψ z|≤D z := by
    unfold signedScaledAllPair D
    simp only [abs_mul,abs_of_nonneg (show 0≤(n:ℝ)/Real.log (n:ℝ) by positivity)]
    calc
      _ ≤ |b z.1| * |b z.2| *((n:ℝ)/Real.log (n:ℝ))*(4/(n:ℝ)) :=
        mul_le_mul_of_nonneg_left (hraw z) (by positivity)
      _ = _ := by unfold A; field_simp [hn0.ne',hlog.ne']
  have hP := hb.mul_of_nonneg hb (fun _=>abs_nonneg _) (fun _=>abs_nonneg _)
  have hDsum : Summable D := by
    have hD' : D=(fun z : ℕ×ℕ=>A*(|b z.1| * |b z.2|)) := by funext z; unfold D; ring
    rw [hD']
    exact hP.mul_left A
  have hnorm : Summable (fun z=>‖signedScaledAllPair b n ψ z‖) := by
    simpa only [Real.norm_eq_abs] using hS.abs
  have hBound : |signedCenteredScaledTestError b n ψ|≤A*(∑' i,|b i|)^2 := by
    rw [he,← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hnorm).trans ?_
    simp only [Real.norm_eq_abs]
    refine (hS.abs.tsum_le_tsum hD hDsum).trans_eq ?_
    have hD' : D=(fun z : ℕ×ℕ=>A*(|b z.1| * |b z.2|)) := by funext z; unfold D; ring
    rw [hD',tsum_mul_left,← hb.tsum_mul_tsum hb hP,pow_two]
  have hMassEq : signedCenteredScaledTestError b n ψ=
      blScale n*(signedSquareFiniteMass b n-signedGroupedTotalMass b) := by
    unfold signedCenteredScaledTestError signedSquareFiniteMass signedGroupedTotalMass blScale
    rw [signedGroupedGridMeasure_integral b hb _ 1 zero_le_one (fun _=>by norm_num)]
    simp [ψ]
  rw [hMassEq,abs_mul,abs_of_pos (blScale_pos n hn)] at hBound
  have hh : |signedSquareFiniteMass b n-signedGroupedTotalMass b| * blScale n≤A*(∑' i,|b i|)^2 := by
    rw [mul_comm]
    exact hBound
  have h := (le_div_iff₀ (blScale_pos n hn)).2 hh
  refine h.trans_eq ?_
  unfold A blScale
  field_simp [hlog.ne',hn0.ne']

theorem signedSquareFiniteMass_tendsto (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|)) :
    Tendsto (signedSquareFiniteMass b) atTop (𝓝 (signedGroupedTotalMass b)) := by
  have hz : Tendsto (fun n : ℕ=>(4/(n:ℝ))*(∑' i,|b i|)^2) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x:=(4:ℝ))).div_atTop tendsto_natCast_atTop_atTop
    simpa only [zero_mul] using h.mul_const ((∑' i,|b i|)^2)
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖signedSquareFiniteMass b n-signedGroupedTotalMass b‖≤(4/(n:ℝ))*(∑' i,|b i|)^2 := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    simpa only [Real.norm_eq_abs] using signedSquareFiniteMass_error b hb n hn
  have h := squeeze_zero_norm' hbound hz
  convert h.add (tendsto_const_nhds (x:=signedGroupedTotalMass b)) using 1
  · funext n
    simp
  · simp

theorem signedSquareFiniteMass_eventually_pos (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (hNZ : ∃ i,b i≠0) : ∀ᶠ n : ℕ in atTop, 0<signedSquareFiniteMass b n :=
  (signedSquareFiniteMass_tendsto b hb).eventually_const_lt (signedGroupedTotalMass_pos b hb hNZ)

theorem signedSquareFiniteMass_eq_real_univ (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|)) (n : ℕ) :
    signedSquareFiniteMass b n=(signedTailSquareMeasure b n).real univ := by
  have h := signedTailSquareMeasure_integral b hb n (fun _=>1)
  rw [MeasureTheory.integral_const,smul_eq_mul,mul_one] at h
  simpa only [signedSquareFiniteMass,mul_one] using h.symm

theorem signedGroupedTarget_integral_abs_le_mass (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (ψ : ℝ→ℝ) (hψ : ∀ x, |ψ x|≤1) :
    |∫ x,ψ x ∂signedGroupedGridMeasure b|≤signedGroupedTotalMass b := by
  let : IsFiniteMeasure (signedGroupedGridMeasure b) := signedGroupedGridMeasure_finite b hb
  have h := norm_integral_le_of_norm_le_const (μ:=signedGroupedGridMeasure b) (f:=ψ) (C:=1)
    (Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs] using hψ x)
  rw [Real.norm_eq_abs,one_mul,← signedGroupedTotalMass_eq_real_univ] at h
  exact h

#print axioms signedSquareFiniteMass_error
#print axioms signedSquareFiniteMass_tendsto
#print axioms signedSquareFiniteMass_eventually_pos
#print axioms signedSquareFiniteMass_eq_real_univ
#print axioms signedGroupedTarget_integral_abs_le_mass
end SineSharpLower
