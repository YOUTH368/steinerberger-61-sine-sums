/- SPDX-License-Identifier: MIT -/
import GeneralLpWindow

set_option warningAsError true
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

theorem modeResonant_iff_sin_zero (m : ℕ) (r : ℝ) :
    modeResonant m r ↔ Real.sin (Real.pi*(((m:ℝ)+1)*r))=0 := by
  unfold modeResonant
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k,by rw [hk]; ring⟩
  · rintro ⟨k,hk⟩
    exact ⟨k,by apply mul_right_cancel₀ Real.pi_ne_zero; linarith⟩

theorem nonresonant_mode_small_window (m : ℕ) (r : ℝ) (hr : ¬modeResonant m r) :
    ∃ δ c : ℝ, 0<δ ∧ 0 < c ∧
      ∀ t : ℝ, |t|≤δ → c ≤ circleGap (((m:ℝ)+1)*(r+t)) := by
  let f : ℝ → ℝ := fun t => |Real.sin (Real.pi*(((m:ℝ)+1)*(r+t)))|
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hpos : 0 < f 0 := by
    apply abs_pos.mpr
    simpa only [add_zero] using (fun h => hr ((modeResonant_iff_sin_zero m r).2 h))
  have hevent : ∀ᶠ t : ℝ in 𝓝 0, f 0/2 < f t :=
    hcont.continuousAt.tendsto.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨ε,hε,hE⟩ := Metric.eventually_nhds_iff.mp hevent
  refine ⟨ε/2,f 0/(2*Real.pi),by linarith,by positivity,fun t ht => ?_⟩
  have hdist : dist t 0 < ε := by rw [Real.dist_eq,sub_zero]; linarith
  have hlow := hE hdist
  have hsin := Real.sin_le (show 0 ≤ Real.pi*circleGap (((m:ℝ)+1)*(r+t)) by
    exact mul_nonneg Real.pi_pos.le (circleGap_bounds _).1)
  rw [← abs_sin_eq_sin_circleGap] at hsin
  change f t ≤ _ at hsin
  apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).2
  nlinarith

private theorem finite_nonresonant_window (M : ℕ) (r : ℝ) :
    ∃ δ c : ℝ, 0<δ ∧ 0 < c ∧
      ∀ m < M, ¬modeResonant m r → ∀ t : ℝ, |t|≤δ →
        c ≤ circleGap (((m:ℝ)+1)*(r+t)) := by
  induction M with
  | zero => exact ⟨1,1,by norm_num,by norm_num,fun m hm => (Nat.not_lt_zero m hm).elim⟩
  | succ M ih =>
    obtain ⟨δ,c,hδ,hc,h⟩ := ih
    by_cases hr : modeResonant M r
    · refine ⟨δ,c,hδ,hc,fun m hm hn t ht => ?_⟩
      by_cases he : m=M
      · subst m; contradiction
      · exact h m (by omega) hn t ht
    · obtain ⟨d,e,hd,he,hM⟩ := nonresonant_mode_small_window M r hr
      refine ⟨min δ d,min c e,lt_min hδ hd,lt_min hc he, fun m hm hn t ht => ?_⟩
      by_cases hm' : m=M
      · subst m
        exact (min_le_right _ _).trans (hM t (ht.trans (min_le_right _ _)))
      · exact (min_le_left _ _).trans (h m (by omega) hn t (ht.trans (min_le_left _ _)))

/-- For each finite prefix and each real center, a positive window radius and
common nonresonant gap exist. Any smaller positive radius also works. -/
theorem localWindowSeparation_exists (M : ℕ) (r : ℝ) :
    ∃ δ c : ℝ, 0<δ ∧ 0 < c ∧ localWindowSeparation M r δ c := by
  obtain ⟨δ,c,hδ,hc,h⟩ := finite_nonresonant_window M r
  let d : ℝ := 1/(2*((M:ℝ)+1))
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨min δ d,c,lt_min hδ hd,hc,?_,?_⟩
  · intro m hm
    have hM : (m:ℝ)+1 ≤ (M:ℝ)+1 := by exact_mod_cast (Nat.succ_le_succ hm.le)
    calc
      _ ≤ ((m:ℝ)+1)*d := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ ((M:ℝ)+1)*d := mul_le_mul_of_nonneg_right hM hd.le
      _ = 1/2 := by dsimp [d]; field_simp
  · intro m hm hn t ht
    exact h m hm hn t (ht.trans (min_le_left _ _))

theorem localWindowSeparation_shrink (M : ℕ) (r δ c d : ℝ) (hd : d≤δ)
    (h : localWindowSeparation M r δ c) :
    localWindowSeparation M r d c := by
  refine ⟨fun m hm => ?_,fun m hm hn t ht => h.2 m hm hn t (ht.trans hd)⟩
  exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans (h.1 m hm)

#print axioms localWindowSeparation_exists
end SineSquareTail
