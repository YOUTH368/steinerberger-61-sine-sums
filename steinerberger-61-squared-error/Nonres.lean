import FinalJoined

open Filter Stein61 Stein61Rate
open scoped Topology

theorem cosine_tail_nonresonant {x : ℝ} (hx : Real.sin (Real.pi*x) ≠ 0)
    {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun n : ℕ =>
      cosHarmonic n (z n) + Real.log (2*|Real.sin (Real.pi*z n)|)) atTop (𝓝 0) := by
  let d := |Real.sin (Real.pi*x)| / 2
  have hd : 0 < d := half_pos (abs_pos.mpr hx)
  have hc : Continuous (fun y : ℝ => |Real.sin (Real.pi*y)|) := by fun_prop
  have hs : ∀ᶠ n in atTop, d < |Real.sin (Real.pi*z n)| :=
    (hc.continuousAt.tendsto.comp hz).eventually (lt_mem_nhds (by change d < |Real.sin (Real.pi*x)|; unfold d; linarith [abs_pos.mpr hx]))
  have hb : ∀ᶠ n in atTop,
      |cosHarmonic n (z n) + Real.log (2*|Real.sin (Real.pi*z n)|)| ≤
        (Real.pi/(2*d)) / ((n : ℝ)+1) := by
    filter_upwards [hs, eventually_ge_atTop 1] with n hn h1
    have hsin := Real.sin_le (show 0 ≤ Real.pi * circleGap (z n) by
      exact mul_nonneg Real.pi_pos.le (circleGap_bounds _).1)
    rw [← Stein61Global.abs_sin_eq_sin_circleGap] at hsin
    have hg : 0 < circleGap (z n) := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le h
      linarith
    have h := (cosHarmonic_logSin_two_regimes n (by omega) (z n) hg).1
    refine h.trans ?_
    push_cast
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hnd : 0 ≤ (n : ℝ)+1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show d ≤ Real.pi*circleGap (z n) by linarith) hnd]
  have hlim : Tendsto (fun n : ℕ => (Real.pi/(2*d)) / ((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hb) hlim

#print axioms cosine_tail_nonresonant
