/- SPDX-License-Identifier: MIT -/
import AdaptiveCenterWeighted
set_option warningAsError true
noncomputable section
open Finset
namespace SineSquareTail

def adaptiveCenterModel (n M : ℕ) (p : ℝ) (r : RationalCyclePoint) : ℝ :=
  (r.1.den:ℝ)^(-2*(p-1))*adaptiveCenterD M r/(n:ℝ)+
  ((r.1.den:ℝ)^(-3*(p-1))*adaptiveJ p (adaptiveRescaledRadius n M r.1.den))*
    adaptiveCenterD M r/(n:ℝ)+
  adaptiveRescaledRadius n M r.1.den*(adaptiveCenterD M r)^p/(n:ℝ)^p

theorem adaptiveCenterD_ge_one (M : ℕ) (r : RationalCyclePoint) : 1≤adaptiveCenterD M r := by
  classical
  unfold adaptiveCenterD
  have h : 0≤∑ m∈range M, if modeResonant m (rationalCycleReal r) then 0 else
    (4/Real.pi*Stein61Fourier.sineWeight m)*(Stein61.circleGap (((m:ℝ)+1)*rationalCycleReal r))⁻¹ := by
    apply Finset.sum_nonneg
    intro m _
    split_ifs
    · norm_num
    · exact mul_nonneg (mul_nonneg (by positivity) (Stein61Fourier.sineWeight_nonneg _))
        (inv_nonneg.mpr (Stein61.circleGap_bounds _).1)
  linarith

theorem adaptiveCenterModel_nonneg (n M : ℕ) (p : ℝ) (hp2 : p≠2) (r : RationalCyclePoint) :
    0≤adaptiveCenterModel n M p r := by
  have hD := adaptiveCenterD_nonneg M r
  have hJ := adaptiveJ_nonneg (R:=adaptiveRescaledRadius n M r.1.den) hp2
  have hR : 0≤adaptiveRescaledRadius n M r.1.den := by unfold adaptiveRescaledRadius; positivity
  unfold adaptiveCenterModel
  positivity

theorem adaptiveErrorModel_nonneg (n M : ℕ) (p : ℝ) (hp2 : p≠2) :
    0≤adaptiveErrorModel n M p := by
  have h1 : 0≤denominatorPowerSum M (linearFirstExponent p) := by
    unfold denominatorPowerSum
    exact Finset.sum_nonneg fun q _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h2 : 0≤adaptiveLinearSecondSum n M p := by
    unfold adaptiveLinearSecondSum
    exact Finset.sum_nonneg fun q _ => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (adaptiveJ_nonneg hp2)
  unfold adaptiveErrorModel
  positivity

/-- Summing the three exact local budget components reduces directly to
the globally balanced error model. -/
theorem adaptiveCenterModel_sum_bound (S : Finset RationalCyclePoint) (n M : ℕ)
    (hn : 0<n) (hM : 0<M) (hS : ∀ r∈S,r.1.den≤M) (p : ℝ) (hp : 1<p) (hp2 : p≠2) :
    (∑ r∈S,adaptiveCenterModel n M p r)≤
      ((adaptiveMomentConst p)^(1/p)+adaptiveMomentConst p/8)*adaptiveErrorModel n M p := by
  let C1 := (adaptiveMomentConst p)^(1/p)
  let C2 := adaptiveMomentConst p/8
  let E1 := denominatorPowerSum M (linearFirstExponent p)/(n:ℝ)
  let E2 := adaptiveLinearSecondSum n M p/(n:ℝ)
  let lam := (n:ℝ)^(1-p)*(M:ℝ)^(p-1)
  have hC1 : 0≤C1 := Real.rpow_nonneg (adaptiveMomentConst_nonneg p) _
  have hC2 : 0≤C2 := div_nonneg (adaptiveMomentConst_nonneg p) (by norm_num)
  have hE1 : 0≤E1 := by
    unfold E1 denominatorPowerSum
    exact div_nonneg (Finset.sum_nonneg fun q _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
  have hE2 : 0≤E2 := by
    unfold E2 adaptiveLinearSecondSum
    exact div_nonneg (Finset.sum_nonneg fun q _ => mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (adaptiveJ_nonneg hp2)) (Nat.cast_nonneg _)
  have hlam : 0≤lam := by unfold lam; positivity
  obtain ⟨h1,h2⟩ := adaptiveCenter_linear_bounds S n M hS p hp hp2
  have h3 := adaptiveCenter_nonlinear_bound S n M hn hM hS p hp
  have hsum : (∑ r∈S,adaptiveCenterModel n M p r)≤C1*E1+C1*E2+C2*lam := by
    unfold adaptiveCenterModel
    simp_rw [div_eq_mul_inv]
    simp only [Finset.sum_add_distrib,← Finset.sum_mul]
    have h1' := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Nat.cast_nonneg n))
    have h2' := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [div_eq_mul_inv] at h3
    calc
      _ ≤ (C1*denominatorPowerSum M (linearFirstExponent p))*(n:ℝ)⁻¹+
          (C1*adaptiveLinearSecondSum n M p)*(n:ℝ)⁻¹+C2*lam :=
        add_le_add (add_le_add h1' h2') (by simpa only [C2,lam,mul_assoc] using h3)
      _ = _ := by unfold E1 E2; ring
  have hmodel : E1+E2+lam≤adaptiveErrorModel n M p := by
    unfold adaptiveErrorModel E1 E2 lam
    have ha : 0≤1/(M:ℝ) := by positivity
    have hb : 0≤1/(n:ℝ) := by positivity
    linarith
  calc
    _ ≤ C1*E1+C1*E2+C2*lam := hsum
    _ ≤ (C1+C2)*(E1+E2+lam) := by
      nlinarith [mul_nonneg hC2 hE1,mul_nonneg hC2 hE2,mul_nonneg hC1 hlam]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmodel (add_nonneg hC1 hC2)

#print axioms adaptiveCenterModel_sum_bound
end SineSquareTail
