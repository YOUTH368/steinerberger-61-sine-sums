/- SPDX-License-Identifier: MIT -/
import SharpTentRingTest
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail

theorem zeroGroupPrefix_power_mul_integrable (n M : ℕ) (hn : 2≤n) (p : ℝ)
    (hp : 1<p) (α : ℝ) (hα : 0≤α) :
    IntervalIntegrable (fun x=>tentRing α x*|zeroGroupPrefix n M x|^p) volume 0 1 := by
  let f (i : ℕ) (x : ℝ) := coeff i*cosTailError n (((i:ℝ)+1)*x)
  let P (x : ℝ) := ∑ i∈range M, |f i x|^p
  let C := (α/2)*((M:ℝ)^(p-1))
  have hF (i : ℕ) : IntegrableOn (fun x=>|f i x|^p) (Icc (0:ℝ) 1) volume := by
    have h := (dilated_cosTailError_power_integrableOn_Icc n i hn p (by linarith) 0 1 (by norm_num)).const_mul ((coeff i)^p)
    change Integrable (fun x=>|f i x|^p) (volume.restrict (Icc (0:ℝ) 1))
    simpa only [f,abs_mul,abs_of_nonneg (coeff_nonneg_zeroGroup i),
      Real.mul_rpow (coeff_nonneg_zeroGroup i) (abs_nonneg _)] using h
  have hP : IntegrableOn P (Icc (0:ℝ) 1) volume := integrable_finsetSum (range M) fun i _ => hF i
  have hCP := hP.const_mul C
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ)≤1)]
  apply hCP.mono'
  · have ht : Continuous (tentRing α) := by
      apply (LipschitzWith.continuous (K:=1) ?_)
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using tentRing_lip_one α x y
    exact (ht.measurable.mul ((Real.continuous_rpow_const (by linarith : 0≤p)).measurable.comp
      (continuous_abs.measurable.comp (zeroGroupPrefix_measurable n M)))).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    have hx : 0≤tentRing α x := tentRing_nonneg _ _
    have hJ := Real.rpow_sum_le_const_mul_sum_rpow (range M) (fun i=>f i x) hp.le
    rw [Finset.card_range] at hJ
    have hnorm : |zeroGroupPrefix n M x|≤∑ i∈range M,|f i x| := by
      unfold zeroGroupPrefix
      calc
        _ ≤ ∑ i∈(range M).filter (fun i:ℕ=>((i:ℝ)+1)*x≤1/2),|f i x| :=
          abs_sum_le_sum_abs _ _
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _=>abs_nonneg (f i x))
    have hpw := Real.rpow_le_rpow (abs_nonneg _) hnorm (by linarith : 0≤p)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc
      _ ≤ (α/2)*|zeroGroupPrefix n M x|^p :=
        mul_le_mul_of_nonneg_right (tentRing_le α x hα) (by positivity)
      _ ≤ (α/2)*((M:ℝ)^(p-1)*P x) :=
        mul_le_mul_of_nonneg_left (hpw.trans hJ) (by positivity)
      _ = _ := by unfold C; ring

/-- Actual finite group lower bound with the periodic tent test. The
contribution is uniform in prefix length, for the stated range of n
and test scale. It does not include the signed contributions of the
other rational groups or the atom measure. -/
theorem tentRing_zeroGroup_lower (n M : ℕ) (hn : 2≤n) (hM : 0<M)
    (p : ℝ) (hp : 1<p) (α : ℝ) (hα : 0<α) (hα1 : α≤1)
    (hsmall : abelW (n+1)≤α/40)
    (hlen : 4*Real.pi/((2*(n:ℝ)+1)*Real.pi)≤α/4) :
    ((α/4)*((1/200)*coeff 0*abelW n/(α/2))^p)*(α/4)/(400*Real.pi) ≤
      ∫ x in (0:ℝ)..1,tentRing α x*|zeroGroupPrefix n M x|^p := by
  have ha : 0<α/4 := by positivity
  have hab : α/4≤α/2 := by linarith
  have hb : α/2≤1/2 := by linarith
  have h := zeroGroupPrefix_actual_window_lower n M hM p (by linarith) (α/4) (α/2)
    ha hab hb (by convert hsmall using 1; ring) (by convert hlen using 1; ring)
  have heq : (∫ x in (α/4)..(α/2), x*|zeroGroupPrefix n M x|^p) =
      ∫ x in (α/4)..(α/2), tentRing α x*|zeroGroupPrefix n M x|^p := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x∈Icc (α/4) (α/2) := by simpa only [uIcc_of_le hab] using hx
    change x*|zeroGroupPrefix n M x|^p=tentRing α x*|zeroGroupPrefix n M x|^p
    rw [tentRing_eq_on_window α x hα hα1 hx']
  rw [heq,show α/2-α/4=α/4 by ring] at h
  exact h.trans (intervalIntegral.integral_mono_interval (by positivity) hab (by linarith)
    (Filter.Eventually.of_forall (fun x=>mul_nonneg (tentRing_nonneg α x) (by positivity)))
    (zeroGroupPrefix_power_mul_integrable n M hn p hp α hα.le))

#print axioms zeroGroupPrefix_power_mul_integrable
#print axioms tentRing_zeroGroup_lower
end SineSharpLower
