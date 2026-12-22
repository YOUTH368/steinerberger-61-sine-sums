/- SPDX-License-Identifier: MIT -/
import GeneralLpWindow
set_option warningAsError true
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

theorem cosTailError_far_le_inv (n : ℕ) (hn : 0<n) (x c : ℝ)
    (hc : 0<c) (hgap : c≤circleGap x) :
    |cosTailError n x| ≤ 1/(c*(n:ℝ)) := by
  have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hg := hc.trans_le hgap
  have h := (cosHarmonic_logSin_two_regimes n hn x hg).1
  change |cosTailError n x|≤_ at h
  refine h.trans (one_div_le_one_div_of_le (by positivity) ?_)
  have hnn : (n:ℝ)≤((n+1:ℕ):ℝ) := by push_cast; linarith
  calc
    _ ≤ circleGap x*(n:ℝ) := mul_le_mul_of_nonneg_right hgap hnR.le
    _ ≤ 2*circleGap x*((n+1:ℕ):ℝ) :=
      mul_le_mul (by linarith) hnn hnR.le (by positivity)

/-- Direct use of the coefficient mass, avoiding any dependence on the size
of the finite mode list. -/
theorem weighted_prefix_abs_le (M : ℕ) (f : ℕ→ℝ) (D : ℝ) (hD : 0≤D)
    (hf : ∀ m<M, |f m|≤D) :
    |-(4/Real.pi)*(∑ m∈Finset.range M,sineWeight m*f m)|≤(2/Real.pi)*D := by
  have hs : (∑ m∈Finset.range M,sineWeight m)≤1/2 := by
    rw [← tsum_sineWeight_eq_half]
    exact summable_sineWeight.sum_le_tsum _ (fun m _ => sineWeight_nonneg m)
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 4/Real.pi)]
  have ht : |∑ m∈Finset.range M,sineWeight m*f m| ≤ (∑ m∈Finset.range M,sineWeight m)*D := by
    calc
      _ ≤ ∑ m∈Finset.range M,|sineWeight m*f m| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range M) (fun m => sineWeight m*f m)
      _ ≤ ∑ m∈Finset.range M,sineWeight m*D := by
        apply Finset.sum_le_sum
        intro m hm
        rw [abs_mul,abs_of_nonneg (sineWeight_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hf m (Finset.mem_range.mp hm)) (sineWeight_nonneg m)
      _ = _ := by rw [Finset.sum_mul]
  calc
    _ ≤ (4/Real.pi)*((∑ m∈Finset.range M,sineWeight m)*D) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ (4/Real.pi)*((1/2)*D) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hD) (by positivity)
    _ = _ := by ring

theorem weighted_prefix_power_le (M : ℕ) (f : ℕ→ℝ) (D p : ℝ) (hD : 0≤D)
    (hp : 0<p) (hf : ∀ m<M, |f m|^p≤D) :
    |-(4/Real.pi)*(∑ m∈Finset.range M,sineWeight m*f m)|^p≤(2/Real.pi)^p*D := by
  have hRoot : 0≤D^(1/p) := Real.rpow_nonneg hD _
  have hpow : (D^(1/p))^p=D := by
    rw [← Real.rpow_mul hD,one_div_mul_cancel hp.ne',Real.rpow_one]
  have hAbs (m : ℕ) (hm : m<M) : |f m|≤D^(1/p) := by
    apply (Real.rpow_le_rpow_iff (abs_nonneg _) hRoot hp).mp
    rw [hpow]
    exact hf m hm
  have h := Real.rpow_le_rpow (abs_nonneg _) (weighted_prefix_abs_le M f _ hRoot hAbs) hp.le
  rw [Real.mul_rpow (by positivity : 0≤2/Real.pi) hRoot,hpow] at h
  exact h

/-- Uniform p-power envelope of every mode in a separated rescaled window,
without a growing finite-mode factor. -/
theorem dilated_mode_window_power_bound_uniform
    (m n : ℕ) (hn : 0<n) (r δ c y p : ℝ) (hδ : 0<δ) (hc : 0<c)
    (hp : 1<p) (hy : y≠0) (hw : |y|≤(n:ℝ)*δ)
    (hsmall : ((m:ℝ)+1)*δ≤1/2) (hcδ : δ≤c) (hcn : 1≤c*(n:ℝ))
    (hsep : ¬modeResonant m r → c≤circleGap (((m:ℝ)+1)*(r+y/(n:ℝ)))) :
    |cosTailError n (((m:ℝ)+1)*(r+y/(n:ℝ)))|^p≤localLpEnvelope p y := by
  have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hm : 0<(m:ℝ)+1 := by positivity
  have hM : (1:ℝ)≤(m:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hp0 : 0<p := by linarith
  classical
  by_cases hr : modeResonant m r
  · obtain ⟨k,hk⟩ := hr
    rw [show ((m:ℝ)+1)*(r+y/(n:ℝ))=(((m:ℝ)+1)*y)/(n:ℝ)+(k:ℝ) by rw [hk]; ring,
      cosTailError_add_int]
    have hcell : |((m:ℝ)+1)*y|/(n:ℝ)≤1/2 := by
      rw [abs_mul,abs_of_pos hm]
      calc
        _ ≤ ((m:ℝ)+1)*((n:ℝ)*δ)/(n:ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw hm.le) hnR.le
        _ = ((m:ℝ)+1)*δ := by field_simp
        _ ≤ _ := hsmall
    have h1 := cosTailError_scaled_power_bound n hn p hp0 _ (mul_ne_zero hm.ne' hy) hcell
    exact h1.trans (localLpEnvelope_antitone_abs p _ y hp hy (by
      rw [abs_mul,abs_of_pos hm]
      exact le_mul_of_one_le_left (abs_nonneg _) hM))
  · have h := cosTailError_far_le_inv n hn _ c hc (hsep hr)
    by_cases hy1 : |y|≤1
    · have h1 : 1/(c*(n:ℝ))≤1 := (div_le_one (by positivity)).2 hcn
      have h2 := Real.rpow_le_rpow (abs_nonneg _) (h.trans h1) hp0.le
      rw [Real.one_rpow] at h2
      exact h2.trans (localLpEnvelope_ge_one p y hp hy hy1)
    · have h1 : 1/(c*(n:ℝ)) ≤ 1/|y| := by
        apply one_div_le_one_div_of_le (abs_pos.mpr hy)
        exact hw.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hcδ hnR.le)
      have hpw := Real.rpow_le_rpow (abs_nonneg _) (h.trans h1) hp0.le
      rw [Real.div_rpow (by norm_num : 0≤(1:ℝ)) (abs_nonneg _),Real.one_rpow,
        one_div,← Real.rpow_neg (abs_nonneg _)] at hpw
      simpa only [localLpEnvelope,if_neg hy1] using hpw

theorem centeredErrorPrefix_window_power_bound_uniform
    (M n : ℕ) (hn : 0<n) (r δ c y p : ℝ)
    (hδ : 0<δ) (hc : 0<c) (hp : 1<p) (hy : y≠0)
    (hsep : localWindowSeparation M r δ c) (hw : |y|≤(n:ℝ)*δ)
    (hcδ : δ≤c) (hcn : 1≤c*(n:ℝ)) :
    |centeredErrorPrefix n M (r+y/(n:ℝ))|^p≤(2/Real.pi)^p*localLpEnvelope p y := by
  have hp0 : 0<p := by linarith
  have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have ht : |y/(n:ℝ)|≤δ := by
    rw [abs_div,abs_of_pos hnR]
    exact (div_le_iff₀ hnR).2 (by linarith)
  unfold centeredErrorPrefix
  apply weighted_prefix_power_le M _ _ p (localLpEnvelope_nonneg p y hp0) hp0
  intro m hm
  exact dilated_mode_window_power_bound_uniform m n hn r δ c y p hδ hc hp hy hw
    (hsep.1 m hm) hcδ hcn (fun hr => hsep.2 m hm hr _ ht)

theorem centeredPrefixProfile_power_bound_uniform (M : ℕ) (r p y : ℝ) (hp : 1<p)
    (hy : y≠0) :
    |centeredPrefixProfile M r y|^p≤(2/Real.pi)^p*localLpEnvelope p y := by
  have hp0 : 0<p := by linarith
  unfold centeredPrefixProfile
  apply weighted_prefix_power_le M _ _ p (localLpEnvelope_nonneg p y hp0) hp0
  intro m hm
  classical
  unfold localModeProfile
  split_ifs
  · have ha : 0<(m:ℝ)+1 := by positivity
    have h1 := cosTailErrorProfile_power_bound p hp0 (((m:ℝ)+1)*y) (mul_ne_zero ha.ne' hy)
    exact h1.trans (localLpEnvelope_antitone_abs p _ y hp hy (by
      rw [abs_mul,abs_of_pos ha]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) m])))
  · rw [abs_zero,Real.zero_rpow hp0.ne']
    exact localLpEnvelope_nonneg p y hp0

#print axioms centeredErrorPrefix_window_power_bound_uniform
#print axioms centeredPrefixProfile_power_bound_uniform
#print axioms weighted_prefix_power_le
end SineSquareTail
