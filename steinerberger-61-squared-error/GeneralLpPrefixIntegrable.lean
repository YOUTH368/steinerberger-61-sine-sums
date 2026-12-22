/- SPDX-License-Identifier: MIT -/
import GeneralLpWindow
set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

theorem dilated_cosTailError_power_integrableOn_Icc (n m : ℕ) (hn : 2 ≤ n) (p : ℝ)
    (hp : 0 < p) (a b : ℝ) (hab : a≤b) :
    IntegrableOn (fun x => |cosTailError n (((m:ℝ)+1)*x)|^p) (Icc a b) volume := by
  have hc : (0:ℝ) < (m:ℝ)+1 := by positivity
  have hh := ((cosErrorPower_periodic n p).intervalIntegrable₀ one_ne_zero
    (cosErrorPower_integral_unit n hn p hp).1 (((m:ℝ)+1)*a) (((m:ℝ)+1)*b)).comp_mul_left (c := (m:ℝ)+1)
  have hI : IntervalIntegrable (fun x : ℝ => cosErrorPower n p (((m:ℝ)+1)*x)) volume a b := by
    convert hh using 1 <;> field_simp [hc.ne']
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hI

/-- Power of a finite Fourier prefix times a bounded measurable test is integrable
on each compact interval, without any resonance-window hypotheses. -/
theorem centeredErrorPrefix_power_mul_integrableOn (n M : ℕ) (hn : 2 ≤ n) (p : ℝ)
    (hp : 1 < p) (a b : ℝ) (hab : a≤b) (ψ : ℝ → ℝ) (hψ : Measurable ψ)
    (G : ℝ) (hG : 0 ≤ G) (hb : ∀ x, |ψ x|≤G) :
    IntegrableOn (fun x => ψ x*|centeredErrorPrefix n M x|^p) (Icc a b) volume := by
  let f (m : ℕ) (x : ℝ) := sineWeight m*cosTailError n (((m:ℝ)+1)*x)
  let P (x : ℝ) := (∑ m ∈ Finset.range M, |f m x|^p)
  let C := G*((4/Real.pi)^p*((M:ℝ)^(p-1)))
  have hF (m : ℕ) : IntegrableOn (fun x => |f m x|^p) (Icc a b) volume := by
    have h := (dilated_cosTailError_power_integrableOn_Icc n m hn p (by linarith) a b hab).const_mul ((sineWeight m)^p)
    change Integrable (fun x => |f m x|^p) (volume.restrict (Icc a b))
    simp_rw [f,abs_mul, abs_of_nonneg (sineWeight_nonneg m),
      Real.mul_rpow (sineWeight_nonneg m) (abs_nonneg _)]
    exact h
  have hP : IntegrableOn P (Icc a b) volume := integrable_finsetSum (Finset.range M) fun m _ => hF m
  have hCP := hP.const_mul C
  apply hCP.mono'
  · have he : Measurable (centeredErrorPrefix n M) := by
      unfold centeredErrorPrefix cosTailError cosHarmonic
      fun_prop
    exact (show Measurable (fun x => ψ x*|centeredErrorPrefix n M x|^p) by fun_prop).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hJ := Real.rpow_sum_le_const_mul_sum_rpow (Finset.range M) (fun m => f m x) hp.le
    rw [Finset.card_range] at hJ
    have hnorm : |∑ m ∈ Finset.range M, f m x| ≤ ∑ m ∈ Finset.range M, |f m x| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range M) (fun m => f m x)
    have hpow := Real.rpow_le_rpow (abs_nonneg _) hnorm (by linarith : 0≤p)
    have he : centeredErrorPrefix n M x = -(4/Real.pi)*∑ m ∈ Finset.range M,f m x := rfl
    rw [he,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 4/Real.pi),
      Real.mul_rpow (by positivity : 0 ≤ 4/Real.pi) (abs_nonneg _)]
    calc
      _ ≤ G*((4/Real.pi)^p*|∑ m ∈ Finset.range M,f m x|^p) :=
        mul_le_mul_of_nonneg_right (hb x) (by positivity)
      _ ≤ G*((4/Real.pi)^p*((M:ℝ)^(p-1)*P x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow.trans hJ) (by positivity)) hG
      _ = _ := by unfold C; ring

theorem centeredErrorPrefix_power_mul_integrableOn_Ioc (n M : ℕ) (hn : 2 ≤ n) (p : ℝ)
    (hp : 1 < p) (a b : ℝ) (hab : a≤b) (ψ : ℝ → ℝ) (hψ : Measurable ψ)
    (G : ℝ) (hG : 0 ≤ G) (hb : ∀ x, |ψ x|≤G) :
    IntegrableOn (fun x => ψ x*|centeredErrorPrefix n M x|^p) (Ioc a b) volume :=
  (centeredErrorPrefix_power_mul_integrableOn n M hn p hp a b hab ψ hψ G hG hb).mono_set Ioc_subset_Icc_self

#print axioms dilated_cosTailError_power_integrableOn_Icc
#print axioms centeredErrorPrefix_power_mul_integrableOn
#print axioms centeredErrorPrefix_power_mul_integrableOn_Ioc
end SineSquareTail
