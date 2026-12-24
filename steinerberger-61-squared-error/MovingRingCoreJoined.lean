/- SPDX-License-Identifier: MIT -/
import CenteredSecondJoined
import Mathlib.MeasureTheory.Function.Floor
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Stein61 Stein61Rate Stein61AlmostEverywhere Stein61Fourier
open scoped ENNReal
namespace SineMovingRing

def movingRing (a x : ℝ) : ℝ := min (circleGap x) (max 0 (a-circleGap x))

theorem movingRing_nonneg (a x : ℝ) : 0≤movingRing a x :=
  le_min (circleGap_bounds x).1 (le_max_left _ _)

theorem movingRing_le (a x : ℝ) (ha : 0≤a) : movingRing a x≤a/2 := by
  unfold movingRing
  by_cases hx : circleGap x≤a/2
  · exact (min_le_left _ _).trans hx
  · exact (min_le_right _ _).trans (max_le (by linarith) (by linarith))

theorem movingRing_periodic (a : ℝ) : Function.Periodic (movingRing a) 1 := by
  intro x
  unfold movingRing circleGap
  rw [show x+1=x+((1:ℤ):ℝ) by norm_num,Int.fract_add_intCast]

/-- One integer realizes the exact circle gap. -/
theorem circleGap_nearest_int (x : ℝ) : ∃ k : ℤ, circleGap x=|x-(k:ℝ)| := by
  unfold circleGap
  have h0 := Int.fract_nonneg x
  have h1 := (Int.fract_lt_one x).le
  by_cases h : Int.fract x≤1-Int.fract x
  · refine ⟨⌊x⌋,?_⟩
    rw [min_eq_left h,Int.fract,abs_of_nonneg]
    exact sub_nonneg.mpr (Int.floor_le x)
  · refine ⟨⌊x⌋+1,?_⟩
    rw [min_eq_right (le_of_not_ge h),Int.fract]
    push_cast
    rw [abs_of_nonpos (by linarith [Int.lt_floor_add_one x])]
    ring

theorem circleGap_le_dist_int (x : ℝ) (k : ℤ) :
    circleGap x≤|x-(k:ℝ)| := by
  unfold circleGap
  by_cases h : k≤⌊x⌋
  · have hK : (k:ℝ)≤(⌊x⌋:ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg (sub_nonneg.mpr (hK.trans (Int.floor_le x)))]
    exact (min_le_left _ _).trans (by unfold Int.fract; linarith)
  · have hK : (⌊x⌋:ℝ)+1≤(k:ℝ) := by exact_mod_cast (show ⌊x⌋+1≤k by omega)
    rw [abs_of_nonpos (by linarith [Int.lt_floor_add_one x])]
    exact (min_le_right _ _).trans (by unfold Int.fract; linarith)

/-- The distance to the integer lattice is 1-Lipschitz, in the one-sided
form needed for the nearest-grid estimate. -/
theorem circleGap_le_abs_sub_add (x y : ℝ) :
    circleGap x≤ |x-y|+circleGap y := by
  obtain ⟨k,hk⟩ := circleGap_nearest_int y
  rw [hk]
  calc
    _ ≤ |x-(k:ℝ)| := circleGap_le_dist_int x k
    _ = |x-y+(y-(k:ℝ))| := by ring_nf
    _ ≤ _ := abs_add_le _ _

theorem movingRing_lip_one (α x y : ℝ) : |movingRing α x-movingRing α y|≤|x-y| := by
  have hxy := circleGap_le_abs_sub_add x y
  have hyx := circleGap_le_abs_sub_add y x
  rw [abs_sub_comm y x] at hyx
  have h (u v D : ℝ) (hD : 0≤D) (hu : u≤v+D) (hv : v≤u+D) :
      min u (max 0 (α-u)) ≤ min v (max 0 (α-v))+D := by
    have h1 : min u (max 0 (α-u))≤v+D := (min_le_left _ _).trans hu
    have h2 : min u (max 0 (α-u))≤max 0 (α-v)+D := by
      apply (min_le_right _ _).trans
      apply max_le
      · exact add_nonneg (le_max_left _ _) hD
      · have ht : α-v≤max 0 (α-v) := le_max_right _ _
        linarith
    calc
      _ ≤ min (v+D) (max 0 (α-v)+D) := le_min h1 h2
      _ = _ := min_add_add_right _ _ _
  have h₁ := h (circleGap x) (circleGap y) |x-y| (abs_nonneg _) (by linarith) (by linarith)
  have h₂ := h (circleGap y) (circleGap x) |x-y| (abs_nonneg _) (by linarith) (by linarith)
  rw [abs_le]
  unfold movingRing
  constructor <;> linarith

theorem movingRing_measurable (a : ℝ) : Measurable (movingRing a) := by
  unfold movingRing circleGap
  have hf : Measurable (Int.fract : ℝ→ℝ) := measurable_fract
  fun_prop

theorem movingRing_eq_on_window (a x : ℝ) (ha : 0<a) (ha1 : a≤1)
    (hx : x∈Icc (a/4) (a/2)) : movingRing a x=x := by
  have hx0 : 0≤x := by linarith [hx.1]
  have hx1 : x<1 := by linarith [hx.2]
  unfold movingRing circleGap
  rw [Int.fract_eq_self.mpr ⟨hx0,hx1⟩, min_eq_left (by linarith [hx.2] : x≤1-x),
    max_eq_right (by linarith [hx.2] : 0≤a-x),
    min_eq_left (by linarith [hx.2] : x≤a-x)]

theorem actualErrorPower_integrable (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 1<p) :
    Integrable (fun x => |centeredSine n x-rateLimit x|^p) unitLebesgue := by
  have hp0 : 0<p := by linarith
  have h := centered_error_eLpNorm_upper n hn p hp
  have hm : MemLp (fun x => centeredSine n x-rateLimit x) (ENNReal.ofReal p) unitLebesgue := by
    refine ⟨?_,h.trans_lt ?_⟩
    · apply Measurable.aestronglyMeasurable
      unfold centeredSine rateLimit
      fun_prop
    · apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hi := hm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hp0.le] using hi

theorem movingRing_actualPower_integrable (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 1<p)
    (a : ℝ) (ha : 0≤a) :
    Integrable (fun x=>movingRing a x*|centeredSine n x-rateLimit x|^p) unitLebesgue := by
  let f (x : ℝ) := |centeredSine n x-rateLimit x|^p
  have hf : Integrable f unitLebesgue := actualErrorPower_integrable n hn p hp
  apply (hf.const_mul (a/2)).mono'
  · exact ((movingRing_measurable a).aestronglyMeasurable.mul hf.1)
  · apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (movingRing_nonneg a x) (by positivity))]
    exact mul_le_mul_of_nonneg_right (movingRing_le a x ha) (by positivity)

theorem movingRing_density_lower (p : ℝ) (hp : 1<p) :
    ∃ b : ℝ, 0<b ∧ b≤1 ∧ ∀ n : ℕ, 2≤n →
      b^2/(16*(n:ℝ)) ≤ (n:ℝ)*(∫ x in (0:ℝ)..1,
        movingRing (b/n) x*|centeredSine n x-rateLimit x|^p) := by
  obtain ⟨c,hc,hth⟩ := ae_centeredSine_rate_threshold 1
  let b := min c 1
  have hb : 0<b := lt_min hc zero_lt_one
  refine ⟨b,hb,min_le_right _ _,?_⟩
  intro n hn
  have hnR : 0<(n:ℝ) := by positivity
  let a := b/(n:ℝ)
  have ha : 0<a := div_pos hb hnR
  have ha1 : a≤1 := (div_le_iff₀ hnR).2 (by
    have h : (2:ℝ)≤n := by exact_mod_cast hn
    linarith [min_le_right c (1:ℝ)])
  let S := Ioc (a/4) (a/2)
  let f (x : ℝ) := movingRing a x*|centeredSine n x-rateLimit x|^p
  have hS : S ⊆ Ioc (0:ℝ) 1 := by
    intro x hx
    exact ⟨by have hh := hx.1; linarith, by have hh := hx.2; linarith⟩
  have hSm : MeasurableSet S := measurableSet_Ioc
  have hvol : unitLebesgue S = ENNReal.ofReal (a/4) := by
    rw [unitLebesgue, Measure.restrict_apply hSm, inter_eq_left.mpr hS]
    change volume (Ioc (a/4) (a/2)) = _
    rw [Real.volume_Ioc,show a/2-a/4=a/4 by ring]
  have hAe : ∀ᵐ x ∂unitLebesgue, S.indicator (fun _=>a/4) x≤f x := by
    filter_upwards [hth n (by omega)] with x hx
    by_cases hxs : x∈S
    · rw [indicator_of_mem hxs]
      have hx0 : 0<x := by have hh := hxs.1; linarith
      have hxc : x≤c/n := by
        calc
          x≤a/2 := hxs.2
          _≤a := by linarith
          _≤c/n := div_le_div_of_nonneg_right (min_le_left _ _) hnR.le
      have hE := hx hx0 hxc
      have hpw : 1≤|centeredSine n x-rateLimit x|^p :=
        Real.one_le_rpow (hE.le.trans (le_abs_self _)) (by linarith)
      unfold f
      rw [movingRing_eq_on_window a x ha ha1 ⟨hxs.1.le,hxs.2⟩]
      calc
        a/4≤x := hxs.1.le
        _≤x*|centeredSine n x-rateLimit x|^p := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hpw hx0.le
    · rw [indicator_of_notMem hxs]
      exact mul_nonneg (movingRing_nonneg _ _) (by positivity)
  have hI : Integrable f unitLebesgue := movingRing_actualPower_integrable n hn p hp a ha.le
  have hF : Integrable (S.indicator (fun _ : ℝ=>a/4)) unitLebesgue := by
    apply (integrable_indicator_iff hSm).2
    exact integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top)
  have h := integral_mono_ae hF hI hAe
  rw [integral_indicator hSm,integral_const] at h
  have hmeasure : (unitLebesgue.restrict S).real univ=a/4 := by
    rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,hvol,ENNReal.toReal_ofReal (by positivity)]
  rw [hmeasure,smul_eq_mul] at h
  change a/4*(a/4) ≤ ∫ x,f x ∂unitLebesgue at h
  have h' := mul_le_mul_of_nonneg_left h hnR.le
  rw [unitLebesgue,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)] at h'
  change (n:ℝ)*(a/4*(a/4)) ≤ _ at h'
  convert h' using 1
  dsimp [a]
  field_simp
  ring

#print axioms movingRing_density_lower
end SineMovingRing
