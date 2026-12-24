import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Normed.Group.Tannery
open scoped BigOperators
namespace Stein61
theorem sin_grid_telescope (a h : ℝ) (n : ℕ) :
    (2 * Real.sin (h/2)) * (∑ j ∈ Finset.range n, Real.sin (a + (j : ℝ) * h)) =
      Real.cos (a-h/2) - Real.cos (a+(n:ℝ)*h-h/2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
    have step : (2 * Real.sin (h/2)) * Real.sin (a+(n:ℝ)*h) =
        Real.cos (a+(n:ℝ)*h-h/2) - Real.cos (a+((n:ℝ)+1)*h-h/2) := by
      rw [show a+((n:ℝ)+1)*h-h/2 = (a+(n:ℝ)*h)+h/2 by ring,
        Real.cos_sub (a+(n:ℝ)*h) (h/2), Real.cos_add (a+(n:ℝ)*h) (h/2)]
      ring
    rw [step]
    ring

theorem cos_grid_abs_bound (a h : ℝ) (n : ℕ) (hs : 0 < Real.sin (h/2)) :
    |∑ j ∈ Finset.range n, Real.cos (a+(j:ℝ)*h)| ≤ 1/Real.sin (h/2) := by
  let S := ∑ j ∈ Finset.range n, Real.cos (a+(j:ℝ)*h)
  have hsum :
      (∑ j ∈ Finset.range n, Real.sin (a+Real.pi/2+(j:ℝ)*h)) = S := by
    apply Finset.sum_congr rfl
    intro j _
    rw [show a+Real.pi/2+(j:ℝ)*h = a+(j:ℝ)*h+Real.pi/2 by ring,
      Real.sin_add_pi_div_two]
  have htel := sin_grid_telescope (a+Real.pi/2) h n
  rw [hsum] at htel
  have hA := congrArg abs htel
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.sin (h/2))] at hA
  have hb : (2*Real.sin (h/2))*|S| ≤ 2 := by
    rw [hA]
    exact (abs_sub _ _).trans ((add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)).trans_eq (by norm_num))
  change |S| ≤ _
  apply (le_div_iff₀ hs).2
  nlinarith

theorem weighted_cos_grid_abs_bound (a h : ℝ) (n : ℕ) (hs : 0 < Real.sin (h/2))
    (w : ℕ → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hmono : Antitone w) :
    |∑ i ∈ Finset.range n, w i * Real.cos (a+(i:ℝ)*h)| ≤ w 0/Real.sin (h/2) := by
  let f (i : ℕ) := Real.cos (a+(i:ℝ)*h)
  let S (j : ℕ) := ∑ i ∈ Finset.range j, f i
  let B := 1/Real.sin (h/2)
  have hB : 0 ≤ B := by positivity
  have hS (j : ℕ) : |S j| ≤ B := cos_grid_abs_bound a h j hs
  let m := n-1
  have hd : (∑ i ∈ Finset.range m, (w i - w (i+1))) = w 0-w m := by
    have aux (j : ℕ) : (∑ i ∈ Finset.range j, (w i - w (i+1))) = w 0-w j := by
      induction j with
      | zero => simp
      | succ j ih => rw [Finset.sum_range_succ,ih]; ring
    exact aux m
  have h₁ : (∑ i ∈ Finset.range n, w i*f i) =
      w m*S n + ∑ i ∈ Finset.range m, (w i-w (i+1))*S (i+1) := by
    have hh := Finset.sum_range_by_parts w f n
    simp only [smul_eq_mul] at hh
    change (∑ i ∈ Finset.range n, w i*f i) = w m*S n -
      ∑ i ∈ Finset.range m,(w (i+1)-w i)*S (i+1) at hh
    rw [hh]
    simp only [sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change |∑ i ∈ Finset.range n,w i*f i| ≤ _
  rw [h₁]
  calc
    _ ≤ |w m*S n|+|∑ i ∈ Finset.range m,(w i-w (i+1))*S (i+1)| := abs_add_le _ _
    _ ≤ w m*B + ∑ i ∈ Finset.range m, (w i-w (i+1))*B := by
      apply add_le_add
      · rw [abs_mul,abs_of_nonneg (hw0 m)]
        exact mul_le_mul_of_nonneg_left (hS _) (hw0 m)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
        intro i _
        have hwi : 0 ≤ w i-w (i+1) := sub_nonneg.mpr (hmono (Nat.le_succ _))
        rw [abs_mul,abs_of_nonneg hwi]
        exact mul_le_mul_of_nonneg_left (hS _) hwi
    _ = _ := by rw [← Finset.sum_mul,hd]; dsimp [B]; ring


noncomputable def cosHarmonic (n : ℕ) (δ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, Real.cos (2*Real.pi*δ*((i+1:ℕ):ℝ))/((i+1:ℕ):ℝ)

theorem cosHarmonic_initial (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hsmall : δ*(n:ℝ) ≤ 1) :
    |cosHarmonic n δ - (harmonic n:ℚ)| ≤ 2*Real.pi^2 := by
  have hH : ((harmonic n : ℚ):ℝ) = ∑ i ∈ Finset.range n, (1:ℝ)/((i+1:ℕ):ℝ) := by
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
  rw [cosHarmonic,hH,←Finset.sum_sub_distrib]
  have he (i : ℕ) (hi : i ∈ Finset.range n) :
      |Real.cos (2*Real.pi*δ*((i+1:ℕ):ℝ))/((i+1:ℕ):ℝ) - 1/((i+1:ℕ):ℝ)| ≤
        2*Real.pi^2*δ^2*(n:ℝ) := by
    let k : ℝ := ↑(i+1:ℕ)
    let z := 2*Real.pi*δ*k
    have hk : 0 < k := by dsimp [k]; positivity
    have hkn : k ≤ n := by dsimp [k]; exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    change |Real.cos z/k-1/k| ≤ _
    rw [div_sub_div_same,abs_div,abs_of_nonneg hk.le,
      abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    apply (div_le_iff₀ hk).2
    have hz : 1-z^2/2 ≤ Real.cos z := Real.one_sub_sq_div_two_le_cos
    have hksq : k^2 ≤ (n:ℝ)*k := by nlinarith [mul_le_mul_of_nonneg_right hkn hk.le]
    have hq := mul_le_mul_of_nonneg_left hksq (show 0 ≤ 2*Real.pi^2*δ^2 by positivity)
    dsimp only [z] at hz
    nlinarith
  calc
    _ ≤ ∑ i ∈ Finset.range n,
        |Real.cos (2*Real.pi*δ*((i+1:ℕ):ℝ))/((i+1:ℕ):ℝ) - 1/((i+1:ℕ):ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n,2*Real.pi^2*δ^2*(n:ℝ) := Finset.sum_le_sum he
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      have hpos : 0 ≤ 1+δ*(n:ℝ) := by positivity
      have hs : (δ*(n:ℝ))^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) hpos]
      nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*Real.pi^2 by positivity)]

theorem cosHarmonic_tail (k m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1/2) :
    |cosHarmonic (k+m) δ-cosHarmonic k δ| ≤ 1/(2*δ*(k+1:ℕ)) := by
  let h := 2*Real.pi*δ
  let a := h*((k+1:ℕ):ℝ)
  let w (i : ℕ) := (1:ℝ)/((k+i+1:ℕ):ℝ)
  have hs0 : 0 < h/2 := by dsimp [h]; positivity
  have hs1 : h/2 ≤ Real.pi/2 := by dsimp [h]; nlinarith [Real.pi_pos]
  have hs : 0 < Real.sin (h/2) := Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_pos])
  have hws (i : ℕ) : 0 ≤ w i := by dsimp [w]; positivity
  have hw : Antitone w := by
    intro i j hij
    dsimp [w]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (by omega : k+i+1 ≤ k+j+1)
  have hh := weighted_cos_grid_abs_bound a h m hs w hws hw
  have he : cosHarmonic (k+m) δ-cosHarmonic k δ =
      ∑ i ∈ Finset.range m, w i*Real.cos (a+(i:ℝ)*h) := by
    rw [cosHarmonic,cosHarmonic,Finset.sum_range_add,add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [a,h,w]
    rw [show 2*Real.pi*δ*((k+i+1:ℕ):ℝ) =
      2*Real.pi*δ*((k+1:ℕ):ℝ)+(i:ℝ)*(2*Real.pi*δ) by push_cast; ring]
    ring
  have hs2 : 2*δ ≤ Real.sin (h/2) := by
    have hh' := Real.mul_le_sin hs0.le hs1
    have he' : 2/Real.pi*(h/2) = 2*δ := by dsimp [h]; field_simp
    rwa [he'] at hh'
  rw [he]
  refine hh.trans ?_
  have hk : (0:ℝ) < ((k+1:ℕ):ℝ) := by positivity
  dsimp only [w]
  rw [Nat.add_zero,div_div,mul_comm]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hs2 hk.le)


noncomputable def circleGap (y : ℝ) : ℝ := min (Int.fract y) (1-Int.fract y)

theorem circleGap_bounds (y : ℝ) : 0 ≤ circleGap y ∧ circleGap y ≤ 1/2 := by
  have h0 := Int.fract_nonneg y
  have h1 := (Int.fract_lt_one y).le
  rw [circleGap]
  refine ⟨le_min h0 (by linarith),?_⟩
  rcases le_or_gt (Int.fract y) (1/2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

theorem cosHarmonic_periodic (n : ℕ) : Function.Periodic (cosHarmonic n) 1 := by
  intro y
  unfold cosHarmonic
  apply Finset.sum_congr rfl
  intro i _
  rw [show 2*Real.pi*(y+1)*((i+1:ℕ):ℝ) =
    2*Real.pi*y*((i+1:ℕ):ℝ)+((i+1:ℕ):ℝ)*(2*Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi]

theorem cosHarmonic_circleGap (n : ℕ) (y : ℝ) :
    cosHarmonic n y = cosHarmonic n (circleGap y) := by
  have h : cosHarmonic n (Int.fract y) = cosHarmonic n y := by
    rw [← Int.self_sub_floor]
    simpa using (cosHarmonic_periodic n).sub_int_mul_eq (x:=y) ⌊y⌋
  rw [← h, circleGap, min_def]
  split_ifs with hle
  · rfl
  · unfold cosHarmonic
    apply Finset.sum_congr rfl
    intro i _
    rw [show 2*Real.pi*(1-Int.fract y)*((i+1:ℕ):ℝ) =
      ((i+1:ℕ):ℝ)*(2*Real.pi) - 2*Real.pi*(Int.fract y)*((i+1:ℕ):ℝ) by ring,
      Real.cos_nat_mul_two_pi_sub]

noncomputable def cutoffLog (n : ℕ) (δ : ℝ) : ℝ :=
  if δ=0 then Real.log n else Real.log (min (n:ℝ) (1/δ))

theorem cosHarmonic_cutoffLog_nonneg (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ2 : δ ≤ 1/2) :
    |cosHarmonic n δ-cutoffLog n δ| ≤ 2*Real.pi^2+2 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
  have hp : 0 ≤ 2*Real.pi^2 := by positivity
  obtain rfl | hδ := hδ0.eq_or_lt
  · rw [cutoffLog,if_pos rfl, cosHarmonic]
    simp only [mul_zero,zero_mul,Real.cos_zero]
    have hsum : (∑ i ∈ Finset.range n, 1/((i+1:ℕ):ℝ)) = (harmonic n:ℚ) := by
      simp [harmonic,one_div]
    rw [hsum]
    have hl : Real.log (n:ℝ) ≤ (harmonic n:ℚ) := by
      calc
        _ ≤ Real.log (↑(n+1:ℕ):ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
        _ ≤ _ := log_add_one_le_harmonic n
    have hu := harmonic_le_one_add_log n
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith
  · let y := min (n:ℝ) (1/δ)
    let k := ⌊y⌋₊
    have hy : 1 ≤ y := le_min hn1 ((le_div_iff₀ hδ).2 (by linarith))
    have hy0 : 0 ≤ y := zero_le_one.trans hy
    have hk : (k:ℝ) ≤ y := Nat.floor_le hy0
    have hkn : k ≤ n := by exact_mod_cast hk.trans (min_le_left _ _)
    have hδk : δ*(k:ℝ) ≤ 1 := by
      have ha := mul_le_mul_of_nonneg_left (hk.trans (min_le_right _ _)) hδ.le
      rwa [mul_one_div_cancel hδ.ne'] at ha
    have hlog : |((harmonic k : ℚ):ℝ)-Real.log y| ≤ 1 := by
      have hl := log_le_harmonic_floor y hy0
      have hu := harmonic_floor_le_one_add_log y hy
      change Real.log y ≤ (harmonic k:ℚ) at hl
      change (harmonic k:ℚ) ≤ 1+Real.log y at hu
      rw [abs_of_nonneg (sub_nonneg.mpr hl)]
      linarith
    have ht : |cosHarmonic n δ-cosHarmonic k δ| ≤ 1 := by
      by_cases he : k=n
      · simp [he]
      · have hyd : y=1/δ := by
          rcases le_or_gt (n:ℝ) (1/δ) with h | h
          · have hyN : y=(n:ℝ) := min_eq_left h
            have : k=n := by dsimp [k]; rw [hyN,Nat.floor_natCast]
            contradiction
          · exact min_eq_right h.le
        have hN : n=k+(n-k) := by omega
        have htt := cosHarmonic_tail k (n-k) δ hδ hδ2
        rw [← hN] at htt
        refine htt.trans ?_
        have hfloor : y<((k+1:ℕ):ℝ) := by
          dsimp [k]
          push_cast
          exact Nat.lt_floor_add_one _
        have hδ' : 1 ≤ δ*((k+1:ℕ):ℝ) := by
          rw [hyd] at hfloor
          have hh := (div_lt_iff₀ hδ).1 hfloor
          linarith
        apply (div_le_iff₀ (by positivity)).2
        linarith
    rw [cutoffLog,if_neg hδ.ne']
    change |cosHarmonic n δ-Real.log y| ≤ _
    rw [show cosHarmonic n δ-Real.log y =
      (cosHarmonic n δ-cosHarmonic k δ)+
        ((cosHarmonic k δ-(harmonic k:ℚ))+((harmonic k:ℚ)-Real.log y)) by ring]
    have hrest := (abs_add_le (cosHarmonic k δ-(harmonic k:ℚ))
      ((harmonic k:ℚ)-Real.log y)).trans (add_le_add (cosHarmonic_initial k δ hδ.le hδk) hlog)
    refine (abs_add_le _ _).trans ((add_le_add ht hrest).trans ?_)
    linarith

theorem cosHarmonic_cutoffLog (n : ℕ) (hn : 0 < n) (y : ℝ) :
    |cosHarmonic n y-cutoffLog n (circleGap y)| ≤ 2*Real.pi^2+2 := by
  rw [cosHarmonic_circleGap]
  exact cosHarmonic_cutoffLog_nonneg n hn _ (circleGap_bounds y).1 (circleGap_bounds y).2

#print axioms cosHarmonic_cutoffLog
#print axioms cosHarmonic_initial
#print axioms cosHarmonic_tail
#print axioms weighted_cos_grid_abs_bound
end Stein61

namespace Stein61
open Filter
open scoped Topology
theorem cosHarmonic_cauchy (δ : ℝ) (hd : 0 < δ) (hd2 : δ ≤ 1/2) :
    CauchySeq (fun n => cosHarmonic n δ) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1/(2*δ*ε))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have ht := cosHarmonic_tail N (n-N) δ hd hd2
  rw [Nat.add_sub_of_le hn] at ht
  apply lt_of_le_of_lt ht
  push_cast
  apply (div_lt_iff₀ (by positivity : 0<2*δ*((N:ℝ)+1))).2
  have hh := (div_lt_iff₀ (by positivity : 0<2*δ*ε)).1 hN
  nlinarith [mul_pos (by positivity : 0 < 2*δ) hε]

noncomputable def harmTerm (δ : ℝ) (k : ℕ) : ℝ :=
    Real.cos (2*Real.pi*((k:ℝ)+1)*δ)/((k:ℝ)+1)

theorem radial_harmonic (δ r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    (∑' n : ℕ, harmTerm δ n * r^(n+1)) =
      -Real.log ‖1-(r:ℂ)*Complex.exp (Complex.I*(2*Real.pi*δ:ℝ))‖ := by
  let E := Complex.exp (Complex.I*(2*Real.pi*δ:ℝ))
  have hn : ‖E‖ = 1 := by simp [E, Complex.norm_exp]
  have hz : ‖(r:ℂ)*E‖ < 1 := by simpa [norm_mul, hn, abs_of_pos hr] using hr1
  have hs : HasSum (fun n : ℕ => (((r:ℂ)*E)^(n+1)/((n:ℂ)+1)).re)
      (-Complex.log (1-(r:ℂ)*E)).re := Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_neg_log' hz)
  have hv : (-Complex.log (1-(r:ℂ)*E)).re = -Real.log ‖1-(r:ℂ)*E‖ := by
    rw [Complex.neg_re, Complex.log_re]
  rw [← hv]
  rw [← hs.tsum_eq]
  apply tsum_congr
  intro k
  have hE : E^(k+1) = Complex.exp ((2*Real.pi*((k:ℝ)+1)*δ:ℝ)*Complex.I) := by
    dsimp [E]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  change _ = (((r:ℂ)*E)^(k+1)/((k:ℂ)+1)).re
  rw [mul_pow, hE, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.div_ofReal_re,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp only [harmTerm]
  ring

theorem cosHarmonic_log_limit (δ : ℝ) (hd : 0 < δ) (hd2 : δ ≤ 1/2) :
    Tendsto (fun n => cosHarmonic n δ) atTop (𝓝 (-Real.log (2*Real.sin (Real.pi*δ)))) := by
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cosHarmonic_cauchy δ hd hd2)
  have heq : (fun n => ∑ k ∈ Finset.range n, harmTerm δ k) = (fun n => cosHarmonic n δ) := by
    funext n
    unfold cosHarmonic harmTerm
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    ring
  have hAbel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt (heq.symm ▸ hl)
  have hid : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hseries : Tendsto (fun r : ℝ => ∑' k : ℕ, harmTerm δ k * r^(k+1)) (𝓝[<] 1) (𝓝 l) := by
    convert hid.mul hAbel using 1
    · funext r
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      rw [pow_succ]
      ring
    · simp
  let E := Complex.exp (Complex.I*(2*Real.pi*δ:ℝ))
  have hn : ‖1-E‖ = 2*Real.sin (Real.pi*δ) := by
    have hs : 0 < Real.sin (Real.pi*δ) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by
        calc
          Real.pi*δ ≤ Real.pi*(1/2) := mul_le_mul_of_nonneg_left hd2 Real.pi_pos.le
          _ < Real.pi := by linarith [Real.pi_pos])
    rw [norm_sub_rev]
    dsimp [E]
    rw [Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2*Real.pi*δ/2 = Real.pi*δ by ring, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hc : Continuous (fun r : ℝ => ‖1-(r:ℂ)*E‖) := by fun_prop
  have hne : ‖1-((1:ℝ):ℂ)*E‖ ≠ 0 := by
    rw [Complex.ofReal_one, one_mul, hn]
    have hs : 0 < Real.sin (Real.pi*δ) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by
        calc
          Real.pi*δ ≤ Real.pi*(1/2) := mul_le_mul_of_nonneg_left hd2 Real.pi_pos.le
          _ < Real.pi := by linarith [Real.pi_pos])
    positivity
  have hlog : ContinuousAt Real.log ((fun r : ℝ => ‖1-(r:ℂ)*E‖) 1) :=
    Real.continuousAt_log hne
  have hcont : ContinuousAt (fun r : ℝ => -Real.log ‖1-(r:ℂ)*E‖) 1 :=
    (hlog.comp (f:=fun r : ℝ => ‖1-(r:ℂ)*E‖) (g:=Real.log) (hc.continuousAt (x:=1))).neg
  have hlim := hcont.tendsto.mono_left
    (nhdsWithin_le_nhds (a:=(1:ℝ)) (s:=Set.Iio 1))
  simp only [Complex.ofReal_one, one_mul, hn] at hlim
  have hseries' : Tendsto (fun r : ℝ => -Real.log ‖1-(r:ℂ)*E‖) (𝓝[<] 1) (𝓝 l) := by
    apply hseries.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with r hr
    exact radial_harmonic δ r hr.1 hr.2
  rw [tendsto_nhds_unique hseries' hlim] at hl
  exact hl

#print axioms radial_harmonic
#print axioms cosHarmonic_log_limit
end Stein61
open scoped BigOperators
open MeasureTheory intervalIntegral Set Complex
namespace Stein61Fourier

noncomputable def wave (x : ℝ) : ℂ := (Real.sin (Real.pi*x):ℂ)
noncomputable def waveDeriv (x : ℝ) : ℂ := (Real.pi*Real.cos (Real.pi*x):ℝ)
noncomputable def waveCoeff (n : ℤ) : ℂ :=
  fourierCoeffOn (show (0:ℝ)<1 by norm_num) wave n
noncomputable def waveDerivCoeff (n : ℤ) : ℂ :=
  fourierCoeffOn (show (0:ℝ)<1 by norm_num) waveDeriv n

theorem wave_hasDeriv (x : ℝ) : HasDerivAt wave (waveDeriv x) x := by
  have h := (Real.hasDerivAt_sin (Real.pi*x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
  change HasDerivAt (fun t => (Real.sin (Real.pi*t):ℂ)) ((Real.pi*Real.cos (Real.pi*x):ℝ):ℂ) x
  simpa only [Function.comp_apply,id_eq,mul_one,one_mul,mul_comm Real.pi] using h.ofReal_comp

theorem waveDeriv_hasDeriv (x : ℝ) :
    HasDerivAt waveDeriv (-((Real.pi:ℝ):ℂ)^2*wave x) x := by
  have h := (((Real.hasDerivAt_cos (Real.pi*x)).comp x ((hasDerivAt_id x).const_mul Real.pi)).const_mul Real.pi).ofReal_comp
  convert h using 1
  · rfl
  · simp only [wave,ofReal_mul,ofReal_neg,mul_one]
    ring

theorem waveCoeff_nonzero (n : ℤ) (hn : n ≠ 0) :
    waveCoeff n = (-2:ℂ) / ((Real.pi:ℂ)*(4*(n:ℂ)^2-1)) := by
  let K : ℂ := -2*(Real.pi:ℂ)*I*(n:ℂ)
  have hπ : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have hK : K ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hπ) I_ne_zero) hnC
  have hC1 : Continuous wave := by unfold wave; fun_prop
  have hC2 : Continuous waveDeriv := by unfold waveDeriv; fun_prop
  have ee₁ := fourierCoeffOn_of_hasDerivAt (show (0:ℝ)<1 by norm_num) hn
    (fun x _ => wave_hasDeriv x) (hC2.intervalIntegrable 0 1)
  have ee₂ := fourierCoeffOn_of_hasDerivAt (show (0:ℝ)<1 by norm_num) hn
    (fun x _ => waveDeriv_hasDeriv x) ((hC1.const_mul (-(Real.pi:ℂ)^2)).intervalIntegrable 0 1)
  have hb1 : wave 1-wave 0=0 := by simp [wave]
  have hb2 : waveDeriv 1-waveDeriv 0=-2*(Real.pi:ℂ) := by simp [waveDeriv]; ring
  change waveCoeff n = 1/K*(fourier (-n) (0:ℝ) * (wave 1-wave 0) -
      ((1:ℝ)-(0:ℝ))*waveDerivCoeff n) at ee₁
  change waveDerivCoeff n = 1/K*(fourier (-n) (0:ℝ) * (waveDeriv 1-waveDeriv 0) -
      ((1:ℝ)-(0:ℝ))*fourierCoeffOn _ (fun x => -(Real.pi:ℂ)^2*wave x) n) at ee₂
  have H1 : waveCoeff n = 1/K*(-waveDerivCoeff n) := by
    simpa [hb1,waveCoeff,waveDerivCoeff] using ee₁
  have H2 : waveDerivCoeff n = 1/K*(-2*(Real.pi:ℂ)+(Real.pi:ℂ)^2*waveCoeff n) := by
    rw [fourierCoeffOn.const_mul] at ee₂
    simpa [hb2,waveCoeff,waveDerivCoeff] using ee₂
  have h₁ : waveCoeff n * K = -waveDerivCoeff n := by field_simp [hK] at H1; exact H1
  have h₂ : waveDerivCoeff n*K = -2*(Real.pi:ℂ)+(Real.pi:ℂ)^2*waveCoeff n := by
    field_simp [hK] at H2
    linear_combination H2
  have hEq : (K^2+(Real.pi:ℂ)^2)*waveCoeff n = 2*(Real.pi:ℂ) := by
    linear_combination K*h₁-h₂
  have hsq : K^2= -4*(Real.pi:ℂ)^2*(n:ℂ)^2 := by
    dsimp [K]
    rw [mul_pow,mul_pow,mul_pow, Complex.I_sq]
    ring
  have hco : (4*(n:ℂ)^2-1) ≠ 0 := by
    have h : (1:ℤ) ≤ n^2 := by
      rcases lt_or_gt_of_ne hn with hn' | hn'
      · have hn1 : n ≤ -1 := by omega
        nlinarith
      · have hn1 : 1 ≤ n := by omega
        nlinarith
    have h' : (1:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast h
    have hh : (4*(n:ℝ)^2-1) ≠ 0 := by linarith
    exact_mod_cast hh
  apply (eq_div_iff (mul_ne_zero hπ hco)).2
  rw [hsq] at hEq
  apply mul_left_cancel₀ hπ
  linear_combination -hEq

theorem waveCoeff_zero : waveCoeff 0 = (2:ℂ)/(Real.pi:ℂ) := by
  rw [waveCoeff, fourierCoeffOn_eq_integral]
  simp [sub_zero, wave]
  have hz : (∫ x : ℝ in 0..1, Real.sin (Real.pi*x)) = 2/Real.pi := by
    rw [intervalIntegral.integral_comp_mul_left Real.sin Real.pi_ne_zero]
    norm_num [_root_.integral_sin, div_eq_mul_inv, mul_comm]
  simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]
  rw [intervalIntegral.integral_ofReal, hz]
  norm_cast

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

noncomputable def circleWave : ContinuousMap (AddCircle (1:ℝ)) ℂ :=
  ⟨AddCircle.liftIco 1 0 wave, AddCircle.liftIco_zero_continuous (by simp [wave])
     (by unfold wave; fun_prop)⟩

theorem circleWave_coeff (n : ℤ) : fourierCoeff circleWave n = waveCoeff n := by
  change fourierCoeff (AddCircle.liftIco 1 0 wave) n = _
  simpa [waveCoeff] using (fourierCoeff_liftIco_eq (T:=1) (a:=0) wave n)

noncomputable def sineWeight (k : ℕ) : ℝ := 1/(4*((k:ℝ)+1)^2-1)

theorem sineWeight_nonneg (k : ℕ) : 0 ≤ sineWeight k := by
  unfold sineWeight
  have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg _
  exact one_div_nonneg.mpr (by nlinarith)

theorem summable_sineWeight : Summable sineWeight := by
  have hs : Summable (fun k : ℕ => 1/((k:ℝ)+1)^2) := by
    simpa [Nat.cast_add, one_div] using
      (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2:ℕ)))
  apply hs.of_nonneg_of_le sineWeight_nonneg
  intro k
  have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg _
  unfold sineWeight
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

theorem waveCoeff_even (n : ℤ) : waveCoeff (-n) = waveCoeff n := by
  by_cases h : n=0
  · simp [h]
  rw [waveCoeff_nonzero _ (neg_ne_zero.mpr h), waveCoeff_nonzero _ h]
  simp

theorem waveCoeff_posnat (k : ℕ) :
    waveCoeff ((k:ℤ)+1) = ((-2/Real.pi*sineWeight k:ℝ):ℂ) := by
  rw [waveCoeff_nonzero _ (by omega)]
  push_cast
  unfold sineWeight
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem summable_waveCoeff : Summable waveCoeff := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hs : Summable (fun k : ℕ => waveCoeff (k:ℤ)) := by
    apply (summable_nat_add_iff 1).1
    simpa only [Nat.cast_add, Nat.cast_one, waveCoeff_posnat, Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.summable ((summable_sineWeight.mul_left (-2/Real.pi))))
  exact ⟨hs, by simpa only [waveCoeff_even] using hs⟩

theorem sine_abs_fourier_int (x : ℝ) :
    |Real.sin (Real.pi*x)| = ∑' n : ℤ, (waveCoeff n*fourier n (x:AddCircle (1:ℝ))).re := by
  have hc : circleWave (x:AddCircle (1:ℝ)) = ((|Real.sin (Real.pi*x)| : ℝ):ℂ) := by
    rw [← AddCircle.coe_fract x]
    change AddCircle.liftIco (1:ℝ) 0 wave ((Int.fract x : ℝ) : AddCircle (1:ℝ)) = _
    rw [AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩]
    unfold wave
    have harg : Real.pi*x = Real.pi*Int.fract x + (⌊x⌋:ℝ)*Real.pi := by rw [Int.fract]; ring
    have hb : Real.pi*Int.fract x ≤ Real.pi := by
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (Int.fract_lt_one x).le)]
    rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
      one_mul, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hb)]
  have hs := has_pointwise_sum_fourier_series_of_summable (f:=circleWave)
    (by convert summable_waveCoeff using 1; funext n; exact circleWave_coeff n) (x:AddCircle (1:ℝ))
  simpa only [circleWave_coeff, hc, smul_eq_mul, Function.comp_apply, reCLM_apply, ofReal_re] using
    (reCLM.hasSum hs).tsum_eq.symm

theorem fourierTerm_re (n : ℤ) (x : ℝ) :
    (waveCoeff n * fourier n (x:AddCircle (1:ℝ))).re =
      (waveCoeff n).re * Real.cos (2*Real.pi*(n:ℝ)*x) := by
  have hcoeff : ((waveCoeff n).re:ℂ) = waveCoeff n := by
    by_cases hn : n = 0
    · subst n
      rw [waveCoeff_zero, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]
    · rw [waveCoeff_nonzero _ hn]
      have hc : (-2:ℂ)/((Real.pi:ℂ)*(4*(n:ℂ)^2-1)) =
        ((-2/(Real.pi*(4*(n:ℝ)^2-1)):ℝ):ℂ) := by push_cast; rfl
      rw [hc, Complex.ofReal_re]
  rw [← hcoeff, Complex.re_ofReal_mul, Complex.ofReal_re, fourier_coe_apply]
  congr 1
  rw [← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

theorem summable_fourierTerm_re (x : ℝ) :
    Summable (fun n : ℤ => (waveCoeff n*fourier n (x:AddCircle (1:ℝ))).re) := by
  have hs := has_pointwise_sum_fourier_series_of_summable (f:=circleWave)
    (by convert summable_waveCoeff using 1; funext n; exact circleWave_coeff n) (x:AddCircle (1:ℝ))
  simpa only [circleWave_coeff, smul_eq_mul, Function.comp_apply, reCLM_apply] using
    (reCLM.hasSum hs).summable

theorem sine_abs_fourier (x : ℝ) :
    |Real.sin (Real.pi*x)| = 2/Real.pi - (4/Real.pi) *
      ∑' k : ℕ, sineWeight k * Real.cos (2*Real.pi*((k:ℝ)+1)*x) := by
  let f : ℤ → ℝ := fun n => (waveCoeff n * fourier n (x:AddCircle (1:ℝ))).re
  have he : Function.Even f := by
    intro n
    simp only [f, fourierTerm_re, waveCoeff_even, Int.cast_neg]
    congr 1
    rw [show 2*Real.pi*(-(n:ℝ))*x = -(2*Real.pi*(n:ℝ)*x) by ring, Real.cos_neg]
  have hf : Summable f := summable_fourierTerm_re x
  have hpair := tsum_int_eq_zero_add_two_mul_tsum_pnat he hf
  have hzero : f 0 = 2/Real.pi := by
    simp only [f]
    rw [fourierTerm_re, waveCoeff_zero, ← Complex.ofReal_ofNat, ← Complex.ofReal_div]
    simp
  have hcos : (∑' n : ℕ+, f (n:ℕ)) =
      ∑' k : ℕ, (-2/Real.pi)*(sineWeight k * Real.cos (2*Real.pi*((k:ℝ)+1)*x)) := by
    rw [← Equiv.pnatEquivNat.tsum_eq]
    apply tsum_congr
    intro n
    have hi : ((n:ℕ):ℤ) = (n.natPred:ℤ)+1 := by exact_mod_cast n.natPred_add_one.symm
    simp only [f]
    rw [hi, fourierTerm_re, waveCoeff_posnat, Complex.ofReal_re]
    simp only [show Equiv.pnatEquivNat n = n.natPred by rfl]
    push_cast
    change (-2/Real.pi*sineWeight n.natPred)*Real.cos (2*Real.pi*((n.natPred:ℝ)+1)*x) = _
    ring
  change |Real.sin (Real.pi*x)| = _
  calc
    _ = ∑' n : ℤ, f n := sine_abs_fourier_int x
    _ = _ := by rw [hpair, hzero, hcos, tsum_mul_left]; simp; ring

noncomputable def centeredSine (n : ℕ) (x : ℝ) : ℝ :=
    ∑ k ∈ Finset.range n, (|Real.sin (Real.pi*((k:ℝ)+1)*x)|-2/Real.pi)/((k:ℝ)+1)

theorem summable_weightedCos (t : ℝ) :
    Summable (fun m : ℕ => sineWeight m * Real.cos (2*Real.pi*((m:ℝ)+1)*t)) := by
  apply Summable.of_norm_bounded summable_sineWeight
  intro m
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sineWeight_nonneg m)]
  exact mul_le_of_le_one_right (sineWeight_nonneg m) (Real.abs_cos_le_one _)

theorem centeredSine_fourier (n : ℕ) (x : ℝ) :
    centeredSine n x = -(4/Real.pi) * ∑' m : ℕ,
      sineWeight m * (∑ k ∈ Finset.range n, Real.cos (2*Real.pi*((k:ℝ)+1)*(((m:ℝ)+1)*x))/((k:ℝ)+1)) := by
  unfold centeredSine
  simp_rw [show ∀ k : ℕ, Real.pi*((k:ℝ)+1)*x = Real.pi*(((k:ℝ)+1)*x) by intro k; ring,
    sine_abs_fourier]
  calc
    _ = -(4/Real.pi) * (∑ k ∈ Finset.range n, ∑' m : ℕ,
        (sineWeight m * Real.cos (2*Real.pi*((m:ℝ)+1)*(((k:ℝ)+1)*x)))/((k:ℝ)+1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [tsum_div_const]
      ring
    _ = _ := by
      have hswap :
          (∑' m : ℕ, ∑ k ∈ Finset.range n,
            (sineWeight m * Real.cos (2*Real.pi*((m:ℝ)+1)*(((k:ℝ)+1)*x)))/((k:ℝ)+1)) =
          (∑ k ∈ Finset.range n, ∑' m : ℕ,
            (sineWeight m * Real.cos (2*Real.pi*((m:ℝ)+1)*(((k:ℝ)+1)*x)))/((k:ℝ)+1)) :=
        Summable.tsum_finsetSum (fun k _ => (summable_weightedCos (((k:ℝ)+1)*x)).div_const ((k:ℝ)+1))
      rw [← hswap]
      congr 1
      apply tsum_congr
      intro m
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [show 2*Real.pi*((m:ℝ)+1)*(((k:ℝ)+1)*x)=
        2*Real.pi*((k:ℝ)+1)*(((m:ℝ)+1)*x) by ring]
      ring

#print axioms sine_abs_fourier
#print axioms centeredSine_fourier
end Stein61Fourier 
 
namespace Stein61Global
open Stein61 Stein61Fourier Filter
open scoped Topology BigOperators

noncomputable def globalGap (x : ℝ) (m : ℕ) : ℝ :=
  circleGap (((m:ℝ)+1)*x)

noncomputable def divisorLog (x : ℝ) (m : ℕ) : ℝ :=
  sineWeight m * Real.log (1/globalGap x m)

noncomputable def weightedHarmonic (n : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  sineWeight m * cosHarmonic n (((m:ℝ)+1)*x)

theorem centeredSine_eq_weightedHarmonic (n : ℕ) (x : ℝ) :
    centeredSine n x = -(4/Real.pi) * ∑' m, weightedHarmonic n x m := by
  rw [centeredSine_fourier]
  congr 1
  apply tsum_congr
  intro m
  unfold weightedHarmonic cosHarmonic
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  push_cast
  rw [show 2*Real.pi*((k:ℝ)+1)*(((m:ℝ)+1)*x) =
      2*Real.pi*(((m:ℝ)+1)*x)*((k:ℝ)+1) by ring]

theorem divisorLog_nonneg (x : ℝ) (m : ℕ) (hg : 0 < globalGap x m) :
    0 ≤ divisorLog x m := by
  unfold divisorLog
  apply mul_nonneg (sineWeight_nonneg m) (Real.log_nonneg _)
  have hle := (circleGap_bounds (((m:ℝ)+1)*x)).2
  exact (le_div_iff₀ hg).2 (by unfold globalGap; linarith)

theorem weightedHarmonic_tendsto (x : ℝ) (m : ℕ) (hg : 0 < globalGap x m) :
    Tendsto (fun n => weightedHarmonic n x m) atTop
      (𝓝 (-(sineWeight m * Real.log (2*Real.sin (Real.pi * globalGap x m))))) := by
  have ht := cosHarmonic_log_limit (globalGap x m) hg (circleGap_bounds _).2
  convert (tendsto_const_nhds (x:=sineWeight m)).mul ht using 1
  · funext n
    unfold weightedHarmonic
    rw [cosHarmonic_circleGap]
    rfl
  · simp only [mul_neg]

theorem abs_weightedHarmonic_bound (n : ℕ) (hn : 0 < n) (x : ℝ) (m : ℕ)
    (hg : 0 < globalGap x m) :
    |weightedHarmonic n x m| ≤ (2*Real.pi^2+2)*sineWeight m + divisorLog x m := by
  have ha := abs_le.mp (cosHarmonic_cutoffLog n hn (((m:ℝ)+1)*x))
  change -(2*Real.pi^2+2) ≤ cosHarmonic n (((m:ℝ)+1)*x)-cutoffLog n (globalGap x m) ∧
    cosHarmonic n (((m:ℝ)+1)*x)-cutoffLog n (globalGap x m) ≤ 2*Real.pi^2+2 at ha
  have hg2 : globalGap x m ≤ 1/2 := (circleGap_bounds _).2
  have hq : 1 ≤ 1/globalGap x m := (le_div_iff₀ hg).2 (by linarith)
  have hN : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hcut0 : 0 ≤ cutoffLog n (globalGap x m) := by
    rw [cutoffLog,if_neg hg.ne']
    exact Real.log_nonneg (le_min hN hq)
  have hc : cutoffLog n (globalGap x m) ≤ Real.log (1/globalGap x m) := by
    rw [cutoffLog,if_neg hg.ne']
    exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_min hN hq)) (min_le_right _ _)
  unfold weightedHarmonic divisorLog
  rw [abs_mul, abs_of_nonneg (sineWeight_nonneg m), mul_comm (2*Real.pi^2+2), ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [ha.1, Real.log_nonneg hq], by linarith [ha.2]⟩)
    (sineWeight_nonneg m)

theorem centeredSine_tendsto_finite (x : ℝ)
    (hgap : ∀ m, 0 < globalGap x m) (hdiv : Summable (divisorLog x)) :
    Tendsto (fun n => centeredSine n x) atTop (𝓝 ((4/Real.pi) * ∑' m : ℕ,
      sineWeight m * Real.log (2*Real.sin (Real.pi * globalGap x m)))) := by
  have hb : Summable (fun m => (2*Real.pi^2+2)*sineWeight m + divisorLog x m) :=
    (summable_sineWeight.mul_left _).add hdiv
  have ht := tendsto_tsum_of_dominated_convergence hb (fun m => weightedHarmonic_tendsto x m (hgap m)) (by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    intro m
    simpa only [Real.norm_eq_abs] using abs_weightedHarmonic_bound n hn x m (hgap m))
  have hc := (tendsto_const_nhds (x:=-(4/Real.pi))).mul ht
  simp only [tsum_neg, neg_mul_neg] at hc
  exact hc.congr (fun n => (centeredSine_eq_weightedHarmonic n x).symm)


noncomputable def weightedCutoff (n : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  sineWeight m * cutoffLog n (globalGap x m)

theorem cutoff_bounds (n : ℕ) (hn : 0 < n) (y : ℝ) :
    0 ≤ cutoffLog n (circleGap y) ∧ cutoffLog n (circleGap y) ≤ Real.log n := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  by_cases h : circleGap y = 0
  · simp [cutoffLog, h, Real.log_nonneg hn1]
  · have hpos := lt_of_le_of_ne (circleGap_bounds y).1 (Ne.symm h)
    have hq : 1 ≤ 1/circleGap y := (le_div_iff₀ hpos).2 (by linarith [(circleGap_bounds y).2])
    rw [cutoffLog, if_neg h]
    exact ⟨Real.log_nonneg (le_min hn1 hq),
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_min hn1 hq)) (min_le_left _ _)⟩

theorem summable_weightedCutoff (n : ℕ) (hn : 0 < n) (x : ℝ) : Summable (weightedCutoff n x) := by
  apply (summable_sineWeight.mul_right (Real.log n)).of_nonneg_of_le
  · intro m
    exact mul_nonneg (sineWeight_nonneg m) (cutoff_bounds n hn (((m:ℝ)+1)*x)).1
  · intro m
    exact mul_le_mul_of_nonneg_left (cutoff_bounds n hn (((m:ℝ)+1)*x)).2 (sineWeight_nonneg m)

theorem summable_weightedHarmonic (n : ℕ) (hn : 0 < n) (x : ℝ) :
    Summable (weightedHarmonic n x) := by
  apply Summable.of_norm_bounded ((summable_sineWeight.mul_left (2*Real.pi^2+2)).add
    (summable_weightedCutoff n hn x))
  intro m
  have hb := cutoff_bounds n hn (((m:ℝ)+1)*x)
  have hc := abs_le.mp (cosHarmonic_cutoffLog n hn (((m:ℝ)+1)*x))
  simp only [Real.norm_eq_abs, weightedHarmonic, weightedCutoff, abs_mul,
    abs_of_nonneg (sineWeight_nonneg m)]
  rw [mul_comm (2*Real.pi^2+2), ← mul_add]
  unfold globalGap
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hb.1,hc.1], by linarith [hc.2]⟩)
    (sineWeight_nonneg m)

theorem sum_weightedCutoff_le (n : ℕ) (hn : 0 < n) (x : ℝ) :
    (∑' m, weightedCutoff n x m) - (2*Real.pi^2+2)*(∑' m, sineWeight m) ≤
      ∑' m, weightedHarmonic n x m := by
  have hsum := summable_weightedCutoff n hn x
  rw [← tsum_mul_left, ← Summable.tsum_sub hsum (summable_sineWeight.mul_left _)]
  exact Summable.tsum_le_tsum (fun m => by
    have hh := (abs_le.mp (cosHarmonic_cutoffLog n hn (((m:ℝ)+1)*x))).1
    simp only [weightedCutoff, weightedHarmonic]
    rw [mul_comm (2*Real.pi^2+2), ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by unfold globalGap; linarith) (sineWeight_nonneg m))
    (hsum.sub (summable_sineWeight.mul_left _)) (summable_weightedHarmonic n hn x)

theorem cutoff_eventually_eq (x : ℝ) (m : ℕ) (hg : 0 < globalGap x m) :
    ∀ᶠ n in atTop, weightedCutoff n x m = divisorLog x m := by
  obtain ⟨N, hN⟩ := exists_nat_ge (1/globalGap x m)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hc : (N:ℝ) ≤ n := by exact_mod_cast hn
  rw [weightedCutoff, divisorLog, cutoffLog, if_neg hg.ne', min_eq_right (hN.trans hc)]

theorem weight_pos (m : ℕ) : 0 < sineWeight m := by
  have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  unfold sineWeight
  exact one_div_pos.mpr (by nlinarith)

theorem cutoff_diverges_gap_zero (x : ℝ) (m : ℕ) (hz : globalGap x m = 0) :
    Tendsto (fun n => ∑' k, weightedCutoff n x k) atTop atTop := by
  have hh := Tendsto.const_mul_atTop (weight_pos m) (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_atTop_mono' _ (f₁:=fun n : ℕ => sineWeight m * Real.log n) _ hh
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simpa [weightedCutoff, hz, cutoffLog] using
    (summable_weightedCutoff n hn x).le_tsum m (fun k _ =>
      mul_nonneg (sineWeight_nonneg k) (cutoff_bounds n hn (((k:ℝ)+1)*x)).1)

theorem cutoff_diverges_not_summable (x : ℝ) (hgap : ∀ m, 0 < globalGap x m)
    (hnot : ¬Summable (divisorLog x)) :
    Tendsto (fun n => ∑' k, weightedCutoff n x k) atTop atTop := by
  rw [tendsto_atTop]
  intro R
  obtain ⟨N, hN⟩ : ∃ N : ℕ, R < ∑ k ∈ Finset.range N, divisorLog x k := by
    by_contra hn
    push Not at hn
    exact hnot (summable_of_sum_range_le (fun k => divisorLog_nonneg x k (hgap k)) hn)
  have he : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.range N,
      weightedCutoff n x k = divisorLog x k := by
    exact (eventually_all_finset _).2 (fun k _ => cutoff_eventually_eq x k (hgap k))
  filter_upwards [he, eventually_gt_atTop (0:ℕ)] with n hh hn
  calc
    R ≤ ∑ k ∈ Finset.range N, divisorLog x k := hN.le
    _ = ∑ k ∈ Finset.range N, weightedCutoff n x k :=
      Finset.sum_congr rfl (fun k hk => (hh k hk).symm)
    _ ≤ _ := (summable_weightedCutoff n hn x).sum_le_tsum _ (fun k _ =>
      mul_nonneg (sineWeight_nonneg k) (cutoff_bounds n hn (((k:ℝ)+1)*x)).1)

theorem centeredSine_atBot_of_cutoff (x : ℝ)
    (ht : Tendsto (fun n => ∑' k, weightedCutoff n x k) atTop atTop) :
    Tendsto (fun n => centeredSine n x) atTop atBot := by
  have hH : Tendsto (fun n => ∑' m, weightedHarmonic n x m) atTop atTop := by
    rw [tendsto_atTop]
    intro R
    filter_upwards [eventually_gt_atTop (0:ℕ),
      tendsto_atTop.1 ht (R + (2*Real.pi^2+2)*(∑' m, sineWeight m))] with n hn hh
    linarith [sum_weightedCutoff_le n hn x]
  have he := Tendsto.const_mul_atTop_of_neg (show -(4/Real.pi) < 0 from neg_lt_zero.mpr (by positivity)) hH
  exact he.congr (fun n => (centeredSine_eq_weightedHarmonic n x).symm)

theorem centeredSine_global_dichotomy (x : ℝ) :
    ((∀ m, 0 < globalGap x m) ∧ Summable (divisorLog x) →
      Tendsto (fun n => centeredSine n x) atTop (𝓝 ((4/Real.pi) * ∑' m : ℕ,
        sineWeight m * Real.log (2*Real.sin (Real.pi * globalGap x m))))) ∧
    (¬((∀ m, 0 < globalGap x m) ∧ Summable (divisorLog x)) →
      Tendsto (fun n => centeredSine n x) atTop atBot) := by
  constructor
  · exact fun h => centeredSine_tendsto_finite x h.1 h.2
  · intro hh
    apply centeredSine_atBot_of_cutoff
    by_cases hgap : ∀ m, 0 < globalGap x m
    · exact cutoff_diverges_not_summable x hgap (fun hs => hh ⟨hgap,hs⟩)
    · push Not at hgap
      obtain ⟨m, hm⟩ := hgap
      exact cutoff_diverges_gap_zero x m (le_antisymm hm (circleGap_bounds _).1)

#print axioms centeredSine_tendsto_finite
#print axioms centeredSine_global_dichotomy
end Stein61Global
namespace Stein61Global
open Stein61 Stein61Fourier Filter
open scoped Topology BigOperators

theorem abs_sin_eq_sin_circleGap (x : ℝ) :
    |Real.sin (Real.pi*x)| = Real.sin (Real.pi*circleGap x) := by
  have harg : Real.pi*x = Real.pi*Int.fract x + (⌊x⌋:ℝ)*Real.pi := by rw [Int.fract]; ring
  have hb : Real.pi*Int.fract x ≤ Real.pi := by
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (Int.fract_lt_one x).le)]
  rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
    one_mul, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hb)]
  unfold circleGap
  rcases le_total (Int.fract x) (1-Int.fract x) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, show Real.pi*(1-Int.fract x) = Real.pi-Real.pi*Int.fract x by ring, Real.sin_pi_sub]

theorem centeredSine_as_difference (n : ℕ) (x : ℝ) :
    centeredSine n x = (∑ k ∈ Finset.range n, |Real.sin (Real.pi*((k:ℝ)+1)*x)|/((k:ℝ)+1))
      - (2/Real.pi) * ∑ k ∈ Finset.range n, 1/((k:ℝ)+1) := by
  simp only [centeredSine, sub_div, Finset.sum_sub_distrib, Finset.mul_sum, mul_one_div]

theorem centeredSine_tendsto_finite_logSin (x : ℝ)
    (hgap : ∀ m, 0 < globalGap x m) (hdiv : Summable (divisorLog x)) :
    Tendsto (fun n => centeredSine n x) atTop (𝓝 ((4/Real.pi) * ∑' m : ℕ,
      sineWeight m * Real.log (2*|Real.sin (Real.pi*((m:ℝ)+1)*x)|))) := by
  simp_rw [show ∀ m : ℕ, Real.pi*((m:ℝ)+1)*x = Real.pi*(((m:ℝ)+1)*x) by intro m; ring,
    abs_sin_eq_sin_circleGap]
  exact centeredSine_tendsto_finite x hgap hdiv


theorem centeredSine_atBot_rat (r : ℚ) :
    Tendsto (fun n => centeredSine n (r:ℝ)) atTop atBot := by
  apply centeredSine_atBot_of_cutoff
  apply cutoff_diverges_gap_zero (m:=r.den-1)
  have hq : ((r.den-1:ℕ):ℝ)+1 = (r.den:ℝ) := by exact_mod_cast Nat.sub_add_cancel r.den_pos
  unfold globalGap
  rw [hq]
  have hr : (r.den:ℝ)*(r:ℝ) = (r.num:ℝ) := by
    rw [Rat.cast_def]
    have hd : (r.den:ℝ) ≠ 0 := by exact_mod_cast r.den_nz
    field_simp
  rw [hr, circleGap, Int.fract_intCast]
  norm_num

#print axioms centeredSine_tendsto_finite_logSin
#print axioms centeredSine_atBot_rat
end Stein61Global
namespace Stein61Global
open Stein61 Stein61Fourier Filter
open scoped Topology BigOperators

theorem summable_logSin_of_divisor (x : ℝ) (hgap : ∀ m, 0 < globalGap x m)
    (hdiv : Summable (divisorLog x)) :
    Summable (fun m : ℕ => sineWeight m * Real.log (2*|Real.sin (Real.pi*((m:ℝ)+1)*x)|)) := by
  have hb : Summable (fun m => (2*Real.pi^2+2)*sineWeight m + divisorLog x m) :=
    (summable_sineWeight.mul_left _).add hdiv
  apply Summable.of_norm_bounded hb
  intro m
  have hbound : ∀ᶠ n in atTop, |weightedHarmonic n x m| ≤
      (2*Real.pi^2+2)*sineWeight m + divisorLog x m := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact abs_weightedHarmonic_bound n hn x m (hgap m)
  have hl := le_of_tendsto ((continuous_abs.tendsto _).comp (weightedHarmonic_tendsto x m (hgap m))) hbound
  rw [Real.norm_eq_abs, show Real.pi*((m:ℝ)+1)*x =
    Real.pi*(((m:ℝ)+1)*x) by ring, abs_sin_eq_sin_circleGap]
  simpa only [Function.comp_apply, abs_neg, globalGap] using hl

#print axioms summable_logSin_of_divisor
end Stein61Global
namespace Stein61AlmostEverywhere
open Stein61 Stein61Fourier Stein61Global MeasureTheory intervalIntegral Set Filter
open scoped Topology BigOperators ENNReal NNReal

noncomputable def gapLog (x : ℝ) : ℝ := Real.log (1/circleGap x)

theorem gapLog_periodic : Function.Periodic gapLog 1 := by
  intro x
  simp only [gapLog,circleGap,Int.fract_add_one]

theorem gapLog_nonneg (x : ℝ) : 0 ≤ gapLog x := by
  by_cases h : circleGap x = 0
  · simp [gapLog,h]
  · have hh := lt_of_le_of_ne (circleGap_bounds x).1 (Ne.symm h)
    exact Real.log_nonneg ((le_div_iff₀ hh).2 (by linarith [(circleGap_bounds x).2]))

theorem gapLog_integrable_unit : IntervalIntegrable gapLog volume 0 1 := by
  have hleft : IntervalIntegrable gapLog volume 0 (1/2) := by
    apply (intervalIntegrable_log' (a:=0) (b:=1/2)).neg.congr_uIoo
    rw [uIoo_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    intro x hx
    have hF := Int.fract_eq_self.mpr ⟨hx.1.le, by linarith [hx.2]⟩
    rw [gapLog,circleGap,hF,min_eq_left (by linarith [hx.2]),one_div,Real.log_inv]
    rfl
  have hright : IntervalIntegrable gapLog volume (1/2) 1 := by
    have hf := (intervalIntegrable_log' (a:=0) (b:=1/2)).neg.comp_sub_left 1
    norm_num at hf
    apply hf.symm.congr_uIoo
    rw [uIoo_of_le (by norm_num : (1/2:ℝ) ≤ 1)]
    intro x hx
    have hF := Int.fract_eq_self.mpr ⟨by linarith [hx.1], hx.2⟩
    rw [gapLog,circleGap,hF,min_eq_right (by linarith [hx.1]),one_div,Real.log_inv]
  exact hleft.trans hright

theorem gapLog_integrable_dilate (m : ℕ) :
    IntervalIntegrable (fun x : ℝ => gapLog (((m:ℝ)+1)*x)) volume 0 1 := by
  have hpos : (0:ℝ) < (m:ℝ)+1 := by positivity
  have hh := (gapLog_periodic.intervalIntegrable₀ one_ne_zero gapLog_integrable_unit
    0 ((m:ℝ)+1)).comp_mul_left (c:=(m:ℝ)+1)
  simpa [hpos.ne'] using hh

theorem gapLog_integral_dilate (m : ℕ) :
    (∫ x : ℝ in 0..1, gapLog (((m:ℝ)+1)*x)) = ∫ x : ℝ in 0..1, gapLog x := by
  have hpos : (0:ℝ) < (m:ℝ)+1 := by positivity
  rw [intervalIntegral.integral_comp_mul_left gapLog hpos.ne']
  simp only [mul_zero,mul_one,smul_eq_mul]
  have hi := gapLog_periodic.intervalIntegral_add_zsmul_eq ((m:ℤ)+1) 0
    (gapLog_periodic.intervalIntegrable₀ one_ne_zero gapLog_integrable_unit)
  simp only [zero_add, zsmul_eq_mul, mul_one,Int.cast_add,Int.cast_natCast,Int.cast_one] at hi
  rw [hi, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

theorem gapLog_integral_exact :
    (∫ x : ℝ in 0..1, gapLog x) = 1 + Real.log 2 := by
  have hleft : (∫ x : ℝ in 0..(1/2), gapLog x) =
      ∫ x : ℝ in 0..(1/2), -Real.log x := by
    apply integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    have hF := Int.fract_eq_self.mpr ⟨hx.1.le, by linarith [hx.2]⟩
    rw [gapLog,circleGap,hF,min_eq_left (by linarith [hx.2]),one_div,Real.log_inv]
  have hright : (∫ x : ℝ in (1/2)..1, gapLog x) =
      ∫ x : ℝ in (1/2)..1, -Real.log (1-x) := by
    apply integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    have hF := Int.fract_eq_self.mpr ⟨by linarith [hx.1], hx.2⟩
    rw [gapLog,circleGap,hF,min_eq_right (by linarith [hx.1]),one_div,Real.log_inv]
  have hsym : (∫ x : ℝ in (1/2)..1, -Real.log (1-x)) =
      ∫ x : ℝ in 0..(1/2), -Real.log x := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => -Real.log x) 1]
    norm_num
  have hh := gapLog_periodic.intervalIntegrable₀ one_ne_zero gapLog_integrable_unit
  rw [← integral_add_adjacent_intervals (hh 0 (1/2)) (hh (1/2) 1), hleft, hright, hsym,
    intervalIntegral.integral_neg, _root_.integral_log]
  rw [one_div, Real.log_inv]
  ring

noncomputable def unitLebesgue : Measure ℝ := volume.restrict (Set.Ioc 0 1)

theorem divisorLog_integrable_unit (m : ℕ) :
    Integrable (fun x : ℝ => divisorLog x m) unitLebesgue := by
  have h := (gapLog_integrable_dilate m).const_mul (sineWeight m)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)] at h
  simpa only [IntegrableOn, unitLebesgue, divisorLog, globalGap, gapLog] using h

theorem divisorLog_nonneg_all (x : ℝ) (m : ℕ) : 0 ≤ divisorLog x m :=
  mul_nonneg (sineWeight_nonneg m) (gapLog_nonneg _)

theorem divisorLog_unit_norm (m : ℕ) :
    (∫ x : ℝ, ‖divisorLog x m‖ ∂unitLebesgue) =
      sineWeight m * (∫ x : ℝ in 0..1, gapLog x) := by
  simp_rw [Real.norm_of_nonneg (divisorLog_nonneg_all _ m)]
  unfold unitLebesgue
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  change (∫ x : ℝ in 0..1, sineWeight m * gapLog (((m:ℝ)+1)*x)) = _
  rw [intervalIntegral.integral_const_mul, gapLog_integral_dilate]

theorem a_e_summable_divisorLog : ∀ᵐ x ∂unitLebesgue, Summable (divisorLog x) := by
  have hs : Summable (fun m : ℕ => ∫ x : ℝ, ‖divisorLog x m‖ ∂unitLebesgue) := by
    simp_rw [divisorLog_unit_norm]
    exact summable_sineWeight.mul_right _
  have hnn (m : ℕ) : ∫ x : ℝ, ‖divisorLog x m‖ ∂unitLebesgue ≥ 0 :=
    integral_nonneg (fun _ => norm_nonneg _)
  let A (m : ℕ) : ℝ≥0 := ⟨∫ x : ℝ, ‖divisorLog x m‖ ∂unitLebesgue, hnn m⟩
  have hA : Summable A := NNReal.summable_coe.1 hs
  have he (m : ℕ) : eLpNorm (fun x : ℝ => divisorLog x m) 1 unitLebesgue = (A m:ℝ≥0∞) := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm
      (divisorLog_integrable_unit m)]
    change ENNReal.ofReal ((A m:ℝ≥0):ℝ) = _
    exact ENNReal.ofReal_coe_nnreal
  have hL : (∑' m : ℕ, eLpNorm (fun x : ℝ => divisorLog x m) 1 unitLebesgue) ≠ ∞ := by
    simp_rw [he]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 hA
  have hae := summable_norm_of_tsum_eLpNorm_ne_top (p:=1) le_rfl
    (fun m => (divisorLog_integrable_unit m).aestronglyMeasurable) hL
  filter_upwards [hae] with x hx
  simpa only [Real.norm_of_nonneg (divisorLog_nonneg_all x _)] using hx

theorem circleGap_zero (x : ℝ) : circleGap x = 0 ↔ x ∈ Set.range (Int.cast : ℤ → ℝ) := by
  rw [← Int.fract_eq_zero_iff]
  unfold circleGap
  have hb := Int.fract_nonneg x
  have hc := Int.fract_lt_one x
  constructor
  · intro h
    by_contra hp
    have hh := lt_of_le_of_ne hb (Ne.symm hp)
    have hmin : 0 < min (Int.fract x) (1-Int.fract x) := lt_min hh (by linarith)
    linarith
  · intro h
    simp [h]

theorem a_e_positive_gaps : ∀ᵐ x ∂unitLebesgue, ∀ m : ℕ, 0 < globalGap x m := by
  rw [eventually_countable_forall]
  intro m
  rw [ae_iff]
  have hzero : {x : ℝ | ¬ 0 < globalGap x m} ⊆
      Set.range (fun k : ℤ => (k:ℝ)/((m:ℝ)+1)) := by
    intro x hx
    have hg := (circleGap_bounds (((m:ℝ)+1)*x)).1
    have hz : globalGap x m = 0 := le_antisymm (not_lt.mp hx) hg
    obtain ⟨k,hk⟩ := (circleGap_zero _).1 hz
    refine ⟨k, (div_eq_iff (show (m:ℝ)+1 ≠ 0 by positivity)).2 ?_⟩
    change (k:ℝ) = (((m:ℝ)+1)*x) at hk
    rw [hk,mul_comm]
  exact measure_mono_null hzero (by unfold unitLebesgue; exact (Set.countable_range _).measure_zero _)

theorem centeredSine_ae_tendsto_finite :
    ∀ᵐ x ∂unitLebesgue, Tendsto (fun n => centeredSine n x) atTop
      (𝓝 ((4/Real.pi) * ∑' m : ℕ,
        sineWeight m * Real.log (2*|Real.sin (Real.pi*((m:ℝ)+1)*x)|))) := by
  filter_upwards [a_e_summable_divisorLog, a_e_positive_gaps] with x hsum hgap
  exact centeredSine_tendsto_finite_logSin x hgap hsum

#print axioms centeredSine_ae_tendsto_finite
end Stein61AlmostEverywhere

namespace Stein61Rate
open Stein61 Filter
open scoped Topology

/-- The finite Abel tail bound passes to the exact log-sine limit. -/
theorem cosHarmonic_logSin_far (n : ℕ) (δ : ℝ) (hd : 0 < δ) (hd2 : δ ≤ 1/2) :
    |cosHarmonic n δ + Real.log (2 * Real.sin (Real.pi * δ))| ≤
      1 / (2 * δ * (n + 1 : ℕ)) := by
  have hshift : Tendsto (fun j : ℕ => n + j) atTop atTop := by
    refine tendsto_atTop.2 fun h => ?_
    filter_upwards [eventually_ge_atTop h] with j hj
    omega
  have hlim := ((cosHarmonic_log_limit δ hd hd2).comp hshift).sub_const (cosHarmonic n δ)
  have habs := hlim.abs
  have hB := le_of_tendsto habs (Eventually.of_forall fun j => cosHarmonic_tail n j δ hd hd2)
  rw [show -Real.log (2 * Real.sin (Real.pi * δ)) - cosHarmonic n δ =
    -(cosHarmonic n δ + Real.log (2 * Real.sin (Real.pi * δ))) by ring, abs_neg] at hB
  exact hB

/-- On the initial harmonic scale, only the logarithmic singularity remains. -/
theorem cosHarmonic_logSin_near (n : ℕ) (hn : 0 < n) (δ : ℝ) (hd : 0 < δ)
    (hd2 : δ ≤ 1/2) (hsmall : (n:ℝ)*δ ≤ 1) :
    |cosHarmonic n δ + Real.log (2 * Real.sin (Real.pi * δ))| ≤
      (2*Real.pi^2+2+Real.log (2*Real.pi)) + Real.log (1/((n:ℝ)*δ)) := by
  have hn_real : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs0 : 0 < Real.sin (Real.pi*δ) := Real.sin_pos_of_pos_of_lt_pi
    (by positivity) (by nlinarith [Real.pi_pos])
  have hslo : 2*δ ≤ Real.sin (Real.pi*δ) := by
    have h := Real.mul_le_sin (show 0 ≤ Real.pi * δ by positivity)
      (show Real.pi*δ ≤ Real.pi/2 by nlinarith [Real.pi_pos])
    convert h using 1
    field_simp [Real.pi_ne_zero]
  have hshi : Real.sin (Real.pi*δ) ≤ Real.pi*δ := by
    exact Real.sin_le (by positivity)
  let Q := 2*Real.sin (Real.pi*δ)/δ
  have hQ1 : 1 ≤ Q := (le_div_iff₀ hd).2 (by linarith)
  have hQ2 : Q ≤ 2*Real.pi := (div_le_iff₀ hd).2 (by linarith)
  have hQ0 : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  have hLogQ0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  have hLogQ := Real.log_le_log hQ0 hQ2
  have hLogSmall0 : 0 ≤ Real.log (1/((n:ℝ)*δ)) :=
    Real.log_nonneg ((le_div_iff₀ (mul_pos hn_real hd)).2 (by simpa using hsmall))
  have hmin : min (n:ℝ) (1/δ) = n := min_eq_left ((le_div_iff₀ hd).2 hsmall)
  have hc := cosHarmonic_cutoffLog_nonneg n hn δ hd.le hd2
  rw [cutoffLog, if_neg hd.ne', hmin] at hc
  have hident :
      cosHarmonic n δ + Real.log (2*Real.sin (Real.pi*δ)) =
      (cosHarmonic n δ-Real.log n) + (Real.log Q - Real.log (1/((n:ℝ)*δ))) := by
    rw [Real.log_div (one_ne_zero : (1:ℝ) ≠ 0) (mul_pos hn_real hd).ne',
      Real.log_mul hn_real.ne' hd.ne']
    dsimp [Q]
    rw [Real.log_div (by positivity : 2*Real.sin (Real.pi*δ) ≠ 0) hd.ne', Real.log_one]
    ring
  rw [hident]
  apply (abs_add_le _ _).trans
  rw [add_assoc (2*Real.pi^2+2)]
  apply add_le_add hc
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg hLogQ0, abs_of_nonneg hLogSmall0]
  exact add_le_add hLogQ le_rfl

theorem cosHarmonic_logSin_two_regimes (n : ℕ) (hn : 0 < n) (y : ℝ)
    (hg : 0 < circleGap y) :
    let δ := circleGap y
    let E := |cosHarmonic n y + Real.log (2*|Real.sin (Real.pi*y)|)|
    (E ≤ 1/(2*δ*(n+1:ℕ))) ∧
    ((n:ℝ)*δ ≤ 1 → E ≤ (2*Real.pi^2+2+Real.log (2*Real.pi)) +
      Real.log (1/((n:ℝ)*δ))) := by
  dsimp only
  rw [cosHarmonic_circleGap n y, Stein61Global.abs_sin_eq_sin_circleGap]
  exact ⟨cosHarmonic_logSin_far n _ hg (circleGap_bounds y).2,
    cosHarmonic_logSin_near n hn _ hg (circleGap_bounds y).2⟩

#print axioms cosHarmonic_logSin_far
#print axioms cosHarmonic_logSin_near
#print axioms cosHarmonic_logSin_two_regimes
end Stein61Rate

namespace Stein61Rate
open Stein61

noncomputable def logSinRateConst : ℝ := 2*Real.pi^2+2+Real.log (2*Real.pi)

theorem logSinRateConst_nonneg : 0 ≤ logSinRateConst := by
  have hp := Real.sin_le (show 0 ≤ Real.pi/2 by positivity)
  rw [Real.sin_pi_div_two] at hp
  unfold logSinRateConst
  exact add_nonneg (by positivity) (Real.log_nonneg (by linarith))

/-- A power envelope with integrable singularity at zero and integrable tail at infinity for p>1. -/
theorem cosHarmonic_logSin_power_envelope (n : ℕ) (hn : 0 < n) (y p : ℝ)
    (hgap : 0 < circleGap y) (hp : 0 < p) :
    let u := (n:ℝ)*circleGap y
    let E := |cosHarmonic n y + Real.log (2*|Real.sin (Real.pi*y)|)|
    E ^ p ≤ if u ≤ 1 then (logSinRateConst+2*p)^p * u^(-(1/2):ℝ) else u^(-p) := by
  let u := (n:ℝ)*circleGap y
  let E := |cosHarmonic n y + Real.log (2*|Real.sin (Real.pi*y)|)|
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu : 0 < u := mul_pos hn0 hgap
  obtain ⟨hf, hs⟩ := cosHarmonic_logSin_two_regimes n hn y hgap
  change E ^ p ≤ if u ≤ 1 then (logSinRateConst+2*p)^p * u^(-(1/2):ℝ) else u^(-p)
  split_ifs with hsmall
  · let ε := (1:ℝ)/(2*p)
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hpow := Real.log_le_rpow_div (show 0 ≤ 1/u by positivity) hε
    rw [one_div, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le] at hpow
    change Real.log u⁻¹ ≤ u^(-ε)/ε at hpow
    have hx : u^(-ε)/ε = 2*p * u^(-ε) := by
      dsimp [ε]
      field_simp [hp.ne']
    rw [hx] at hpow
    have hεpow : 1 ≤ u^(-ε) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu hsmall (neg_nonpos.mpr hε.le)
    have hl : E ≤ (logSinRateConst + 2*p) * u^(-ε) := by
      have hh : E ≤ logSinRateConst + Real.log u⁻¹ := by
        simpa only [E,u,logSinRateConst,one_div] using hs hsmall
      have hb := mul_le_mul_of_nonneg_left hεpow logSinRateConst_nonneg
      linarith
    have hq := Real.rpow_le_rpow (show 0 ≤ E by positivity) hl hp.le
    rw [Real.mul_rpow (by linarith [logSinRateConst_nonneg] : 0 ≤ logSinRateConst+2*p)
        (Real.rpow_nonneg hu.le _), ← Real.rpow_mul hu.le] at hq
    have he : -ε*p = -(1/2:ℝ) := by
      dsimp [ε]
      field_simp [hp.ne']
    simpa only [he] using hq
  · have hden : u ≤ 2*circleGap y*(↑(n+1:ℕ):ℝ) := by
      dsimp [u]
      push_cast
      nlinarith [mul_nonneg hn0.le hgap.le]
    have hE : E ≤ u⁻¹ := hf.trans (by simpa only [one_div] using inv_anti₀ hu hden)
    have hq := Real.rpow_le_rpow (show 0 ≤ E by positivity) hE hp.le
    rwa [Real.inv_rpow hu.le, ← Real.rpow_neg hu.le] at hq

#print axioms cosHarmonic_logSin_power_envelope
end Stein61Rate

namespace Stein61Rate
open Stein61 Stein61Fourier Stein61Global
open scoped BigOperators

theorem tsum_sineWeight_eq_half : (∑' m : ℕ, sineWeight m) = 1/2 := by
  have h := sine_abs_fourier 0
  simp only [mul_zero, Real.sin_zero, abs_zero, Real.cos_zero, mul_one] at h
  field_simp [Real.pi_ne_zero] at h
  linarith

/-- The first logarithmic moment of the Fourier weights is finite. -/
theorem summable_sineWeight_log : Summable
    (fun m : ℕ => sineWeight m * Real.log (2*Real.pi*((m:ℝ)+1))) := by
  have hs : Summable (fun m : ℕ => ((m:ℝ)+1) ^ (-(3/2):ℝ)) := by
    simpa [Nat.cast_add] using (summable_nat_add_iff 1).2
      (Real.summable_nat_rpow.mpr (by norm_num : (-(3/2):ℝ) < -1))
  apply ((hs.mul_left 2).add (summable_sineWeight.mul_left (Real.log (2*Real.pi)))).of_nonneg_of_le
  · intro m
    apply mul_nonneg (sineWeight_nonneg m)
    apply Real.log_nonneg
    have hm : (1:ℝ) ≤ (m:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hp := Real.sin_le (show 0 ≤ Real.pi/2 by positivity)
    rw [Real.sin_pi_div_two] at hp
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) Real.pi_pos.le]
  · intro m
    let u : ℝ := (m:ℝ)+1
    have hu : 0 < u := by dsimp [u]; positivity
    have h1u : 1 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hl : Real.log u ≤ 2 * u ^ (1/2:ℝ) := by
      have := Real.log_le_rpow_div hu.le (by norm_num : (0:ℝ) < 1/2)
      linarith
    have hw : sineWeight m ≤ (u^2)⁻¹ := by
      rw [sineWeight, one_div]
      change (4*u^2-1)⁻¹ ≤ (u^2)⁻¹
      exact inv_anti₀ (by positivity) (by nlinarith)
    have hEq : (u^2)⁻¹ * (2 * u ^ (1/2 : ℝ)) = 2 * u ^ (-(3/2) : ℝ) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_neg hu.le]
      push_cast
      rw [mul_left_comm, ← Real.rpow_add hu]
      norm_num
    change sineWeight m * Real.log (2*Real.pi*u) ≤
      2*u ^ (-(3/2):ℝ) + Real.log (2*Real.pi)*sineWeight m
    rw [Real.log_mul (by positivity : 2*Real.pi ≠ 0) hu.ne', mul_add, mul_comm (sineWeight m) (Real.log _)]
    rw [add_comm (2*u ^ (-(3/2):ℝ))]
    apply add_le_add le_rfl
    rw [← hEq]
    exact (mul_le_mul_of_nonneg_left hl (sineWeight_nonneg m)).trans
      (mul_le_mul_of_nonneg_right hw (by positivity))

noncomputable def rateLimit (x : ℝ) : ℝ :=
  (4/Real.pi) * ∑' m : ℕ, sineWeight m * Real.log (2*|Real.sin (Real.pi*((m:ℝ)+1)*x)|)

noncomputable def rateLimitConst : ℝ := (4/Real.pi) *
  ∑' m : ℕ, sineWeight m * Real.log (2*Real.pi*((m:ℝ)+1))

theorem rateLimit_log_upper (x : ℝ) (hx : 0 < x) (hgap : ∀ m, 0 < globalGap x m)
    (hdiv : Summable (divisorLog x)) :
    rateLimit x ≤ (2/Real.pi)*Real.log x + rateLimitConst := by
  have hs := summable_logSin_of_divisor x hgap hdiv
  have hb := (summable_sineWeight.mul_right (Real.log x)).add summable_sineWeight_log
  have htu := Summable.tsum_le_tsum (f := fun m : ℕ =>
    sineWeight m * Real.log (2*|Real.sin (Real.pi*((m:ℝ)+1)*x)|)) (g := fun m : ℕ =>
    sineWeight m * Real.log x +
      sineWeight m * Real.log (2*Real.pi*((m:ℝ)+1))) ?_ hs hb
  · rw [Summable.tsum_add (summable_sineWeight.mul_right _) summable_sineWeight_log,
      tsum_mul_right, tsum_sineWeight_eq_half] at htu
    rw [rateLimit,rateLimitConst]
    have h := mul_le_mul_of_nonneg_left htu (show 0 ≤ 4/Real.pi by positivity)
    let B : ℝ := ∑' m : ℕ, sineWeight m * Real.log (2*Real.pi*((m:ℝ)+1))
    have he : (4/Real.pi)*((1/2)*Real.log x+B) = (2/Real.pi)*Real.log x+(4/Real.pi)*B := by ring
    rw [← he]
    exact h
  · intro m
    let u : ℝ := (m:ℝ)+1
    have hu : 0 < u := by dsimp [u]; positivity
    rw [← mul_add, ← Real.log_mul hx.ne' (by positivity : 2*Real.pi*u ≠ 0)]
    apply mul_le_mul_of_nonneg_left _ (sineWeight_nonneg m)
    apply Real.log_le_log
    · rw [show Real.pi*((m:ℝ)+1)*x = Real.pi*(((m:ℝ)+1)*x) by ring,
        abs_sin_eq_sin_circleGap]
      apply mul_pos (by norm_num)
      apply Real.sin_pos_of_pos_of_lt_pi
      · exact mul_pos Real.pi_pos (hgap m)
      · have h := (circleGap_bounds (((m:ℝ)+1)*x)).2
        nlinarith [Real.pi_pos]
    · have h : |Real.sin (Real.pi*u*x)| ≤ |Real.pi*u*x| := Real.abs_sin_le_abs
      rw [abs_of_pos (by positivity : 0 < Real.pi*u*x)] at h
      nlinarith

theorem centeredSine_rate_lower (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 < x)
    (hgap : ∀ m, 0 < globalGap x m) (hdiv : Summable (divisorLog x)) :
    (2/Real.pi)*(Real.log (1/((n:ℝ)*x))-1) - rateLimitConst ≤
      centeredSine n x - rateLimit x := by
  have hn_real : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := rateLimit_log_upper x hx hgap hdiv
  have h₂ : -(2/Real.pi)*(1+Real.log n) ≤ centeredSine n x := by
    rw [centeredSine_as_difference]
    have hs : 0 ≤ ∑ k ∈ Finset.range n, |Real.sin (Real.pi*((k:ℝ)+1)*x)|/((k:ℝ)+1) :=
      Finset.sum_nonneg fun k _ => by positivity
    have hH : (∑ k ∈ Finset.range n, 1/((k:ℝ)+1)) = ((harmonic n:ℚ):ℝ) := by
      simp [harmonic, one_div]
    rw [hH]
    have hb := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n)
      (show (0:ℝ) ≤ 2/Real.pi by positivity)
    linarith
  rw [Real.log_div one_ne_zero (mul_pos hn_real hx).ne', Real.log_mul hn_real.ne' hx.ne', Real.log_one]
  linarith


/-- Every threshold is exceeded on a shrinking interval at almost every regular point. -/
theorem centeredSine_rate_threshold (M : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ x : ℝ,
      0 < x → x ≤ c/n → (∀ m, 0 < globalGap x m) → Summable (divisorLog x) →
      M < centeredSine n x - rateLimit x := by
  let d : ℝ := 2 + (Real.pi/2)*(M+rateLimitConst)
  refine ⟨Real.exp (-d), Real.exp_pos _, ?_⟩
  intro n hn x hx hc hgap hdiv
  have hn_real : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnx : 0 < (n:ℝ)*x := mul_pos hn_real hx
  have hc' : (n:ℝ)*x ≤ Real.exp (-d) := by
    have h := (le_div_iff₀ hn_real).1 hc
    simpa [mul_comm] using h
  have hl := Real.log_le_log hnx hc'
  rw [Real.log_exp] at hl
  have hh := centeredSine_rate_lower n hn x hx hgap hdiv
  rw [Real.log_div one_ne_zero hnx.ne', Real.log_one, zero_sub] at hh
  have hfac : 0 < 2/Real.pi := by positivity
  have he : (2/Real.pi)*(d-1)-rateLimitConst = M + 2/Real.pi := by
    dsimp [d]
    field_simp [Real.pi_ne_zero]; ring
  have hbig : M + 2/Real.pi ≤ centeredSine n x - rateLimit x := by
    rw [← he]
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_left (by linarith : d-1 ≤ -Real.log ((n:ℝ)*x)-1) hfac.le) _).trans hh
  linarith

open MeasureTheory Stein61AlmostEverywhere in
/-- The bound applies to the usual almost-everywhere finite log-sine representative. -/
theorem ae_centeredSine_rate_threshold (M : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      ∀ᵐ x ∂unitLebesgue, 0 < x → x ≤ c/n → M < centeredSine n x - rateLimit x := by
  obtain ⟨c,hc,h⟩ := centeredSine_rate_threshold M
  refine ⟨c,hc,fun n hn => ?_⟩
  filter_upwards [a_e_positive_gaps, a_e_summable_divisorLog] with x hg hd
  intro hx hcx
  exact h n hn x hx hcx hg hd

#print axioms centeredSine_rate_lower
#print axioms ae_centeredSine_rate_threshold
end Stein61Rate

namespace Stein61Rate
open MeasureTheory Set Stein61Fourier Stein61AlmostEverywhere
open scoped ENNReal

/-- Uniform lower bound for every positive finite-power error moment. -/
theorem centeredSine_error_moment_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ p : ℝ, 0 ≤ p →
      ENNReal.ofReal (c/n) ≤ ∫⁻ x, ENNReal.ofReal (|centeredSine n x - rateLimit x|^p) ∂unitLebesgue := by
  obtain ⟨c,hc,h⟩ := ae_centeredSine_rate_threshold 1
  refine ⟨min c 1, lt_min hc zero_lt_one, fun n hn p hp => ?_⟩
  let d : ℝ := min c 1 / n
  let S := Ioc (0:ℝ) d
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hn)
  have hd1 : d ≤ 1 := by
    apply (div_le_iff₀ hn0).2
    exact (min_le_right _ _).trans (by simpa using hn1)
  have hdc : d ≤ c/n := div_le_div_of_nonneg_right (min_le_left _ _) hn0.le
  have hS : S ⊆ Ioc 0 1 := Ioc_subset_Ioc_right hd1
  have hSm : MeasurableSet S := measurableSet_Ioc
  have hvol : unitLebesgue S = ENNReal.ofReal d := by
    rw [unitLebesgue, Measure.restrict_apply hSm, inter_eq_left.mpr hS]
    change volume (Ioc (0:ℝ) d) = _
    rw [Real.volume_Ioc, sub_zero]
  have hm : ∀ᵐ x ∂unitLebesgue, S.indicator (fun _ => (1:ℝ≥0∞)) x ≤
      ENNReal.ofReal (|centeredSine n x - rateLimit x|^p) := by
    filter_upwards [h n hn] with x hx
    by_cases hxs : x ∈ S
    · rw [indicator_of_mem hxs]
      have he := hx hxs.1 (hxs.2.trans hdc)
      have habs : 1 ≤ |centeredSine n x - rateLimit x| := he.le.trans (le_abs_self _)
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (Real.one_le_rpow habs hp)
    · rw [indicator_of_notMem hxs]
      exact zero_le
  have hi := lintegral_mono_ae hm
  rwa [lintegral_indicator_fun_one hSm, hvol] at hi


/-- At every finite partial sum, the error has no a.e. finite upper bound in absolute value. -/
theorem centeredSine_error_not_ae_bounded (n : ℕ) (hn : 0 < n) (M : ℝ) :
    ¬ (∀ᵐ x ∂unitLebesgue, |centeredSine n x - rateLimit x| ≤ M) := by
  intro hB
  obtain ⟨c,hc,h⟩ := ae_centeredSine_rate_threshold M
  let d : ℝ := min c 1 / n
  let S := Ioc (0:ℝ) d
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hn)
  have hd : 0 < d := div_pos (lt_min hc zero_lt_one) hn0
  have hd1 : d ≤ 1 := by
    apply (div_le_iff₀ hn0).2
    exact (min_le_right _ _).trans (by simpa using hn1)
  have hdc : d ≤ c/n := div_le_div_of_nonneg_right (min_le_left _ _) hn0.le
  have hS : S ⊆ Ioc 0 1 := Ioc_subset_Ioc_right hd1
  have hSm : MeasurableSet S := measurableSet_Ioc
  have hvol : unitLebesgue S = ENNReal.ofReal d := by
    rw [unitLebesgue, Measure.restrict_apply hSm, inter_eq_left.mpr hS]
    change volume (Ioc (0:ℝ) d) = _
    rw [Real.volume_Ioc, sub_zero]
  have hnot : ∀ᵐ x ∂unitLebesgue, x ∉ S := by
    filter_upwards [h n hn, hB] with x hx hBx hxs
    exact not_lt_of_ge (le_trans (le_abs_self _) hBx) (hx hxs.1 (hxs.2.trans hdc))
  have hs : {x : ℝ | ¬ x ∉ S} = S := by ext; simp
  have hz : unitLebesgue S = 0 := by rwa [ae_iff, hs] at hnot
  rw [hvol] at hz
  exact (ENNReal.ofReal_pos.mpr hd).ne' hz

#print axioms centeredSine_error_not_ae_bounded
#print axioms centeredSine_error_moment_lower
end Stein61Rate

namespace Stein61Rate
open MeasureTheory intervalIntegral Set

/-- The near-envelope power singularity has a finite integral of exact order 1/n. -/
theorem rateNear_integral (n : ℝ) (hn : 0 < n) :
    (∫ x in (0:ℝ)..(1/n), (n*x)^(-(1/2):ℝ)) = 2/n := by
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => x^(-(1/2):ℝ)) hn.ne']
  simp only [mul_zero, smul_eq_mul]
  rw [mul_one_div_cancel hn.ne', integral_rpow (Or.inl (by norm_num))]
  norm_num
  ring

/-- The far-envelope integral has order 1/n if p>1. -/
theorem rateFar_integral_le (n p : ℝ) (hn : 2 ≤ n) (hp : 1 < p) :
    (∫ x in (1/n)..(1/2), (n*x)^(-p)) ≤ 1/(n*(p-1)) := by
  have hn0 : 0 < n := by linarith
  have hnp : 1 ≤ n/2 := by linarith
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => x^(-p)) hn0.ne']
  simp only [mul_one_div_cancel hn0.ne', mul_one_div, smul_eq_mul]
  rw [integral_rpow (Or.inr ⟨by linarith, ?_⟩), Real.one_rpow]
  · have hden : 0 < p-1 := by linarith
    have hf : ((n/2)^(-p+1)-1)/(-p+1) ≤ 1/(p-1) := by
      rw [show -p+1 = -(p-1) by ring, div_neg]
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg (by positivity : 0 ≤ n/2) (-(p-1))]) hden.le
    calc
      _ ≤ n⁻¹*(1/(p-1)) := mul_le_mul_of_nonneg_left hf (by positivity)
      _ = _ := by rw [← one_div, one_div_mul_one_div]
  · rw [uIcc_of_le hnp]
    simp

/-- The far-envelope integral has logarithmic loss at p=1. -/
theorem rateFar_integral_one_le (n : ℝ) (hn : 2 ≤ n) :
    (∫ x in (1/n)..(1/2), (n*x)⁻¹) ≤ Real.log n/n := by
  have hn0 : 0 < n := by linarith
  have hnp : 1 ≤ n/2 := by linarith
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => x⁻¹) hn0.ne']
  simp only [mul_one_div_cancel hn0.ne', mul_one_div, smul_eq_mul]
  rw [_root_.integral_inv (by rw [uIcc_of_le hnp]; simp), div_one, div_eq_mul_inv]
  simp only [div_eq_mul_inv]
  rw [mul_comm n⁻¹]
  refine mul_le_mul_of_nonneg_right (Real.log_le_log (by positivity) ?_) (by positivity)
  exact mul_le_of_le_one_right hn0.le (by norm_num)

#print axioms rateNear_integral
#print axioms rateFar_integral_le
#print axioms rateFar_integral_one_le
end Stein61Rate

namespace Stein61Rate
open Stein61 MeasureTheory Set intervalIntegral Filter

noncomputable def cosErrorPower (n : ℕ) (p x : ℝ) : ℝ :=
  |cosHarmonic n x + Real.log (2*|Real.sin (Real.pi*x)|)| ^ p

theorem measurable_cosErrorPower (n : ℕ) (p : ℝ) : Measurable (cosErrorPower n p) := by
  unfold cosErrorPower cosHarmonic
  fun_prop

theorem circleGap_eq_on_half {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 1/2) : circleGap x = x := by
  rw [circleGap, Int.fract_eq_self.mpr ⟨hx, by linarith⟩, min_eq_left]
  linarith

/-- Integrability and comparison on each side of the transition x=1/n. -/
theorem cosErrorPower_half_split (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp : 0 < p) :
    IntervalIntegrable (cosErrorPower n p) volume 0 (1/2) ∧
    (∫ x in (0:ℝ)..(1/2), cosErrorPower n p x) ≤
      (logSinRateConst+2*p)^p * (2/n) +
        ∫ x in (1/(n:ℝ))..(1/2), ((n:ℝ)*x)^(-p) := by
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hcut0 : 0 < 1/(n:ℝ) := by positivity
  have hcut : 1/(n:ℝ) ≤ 1/2 := (div_le_iff₀ hn0).2 (by linarith)
  have hn1 : 0 < n := by omega
  let A : ℝ := (logSinRateConst+2*p)^p
  let L := fun x : ℝ => A * ((n:ℝ)*x)^(-(1/2):ℝ)
  let R := fun x : ℝ => ((n:ℝ)*x)^(-p)
  have hiL : IntervalIntegrable L volume 0 (1/n) := by
    have hh := (intervalIntegrable_rpow' (a := 0) (b := (n:ℝ)*(1/n)) (r := -(1/2:ℝ)) (by norm_num)).comp_mul_left (c := (n:ℝ))
    have hh' : IntervalIntegrable (fun x : ℝ => ((n:ℝ)*x)^(-(1/2):ℝ)) volume 0 (1/n) := by
      simpa [hn0.ne'] using hh
    exact hh'.const_mul A
  have hiR : IntervalIntegrable R volume (1/n) (1/2) := by
    have hc : (n:ℝ)*(1/n) ≤ n*(1/2) := mul_le_mul_of_nonneg_left hcut hn0.le
    have hzero : (0:ℝ) ∉ uIcc ((n:ℝ)*(1/n)) (n*(1/2)) := by
      rw [uIcc_of_le hc]
      intro h
      exact (not_le_of_gt (mul_pos hn0 hcut0)) h.1
    have hh := (intervalIntegrable_rpow (μ := volume) (r := -p) (Or.inr hzero)).comp_mul_left (c := (n:ℝ))
    simpa [R,hn0.ne'] using hh
  have hL (x : ℝ) (hx : x ∈ Ioc (0:ℝ) (1/n)) : cosErrorPower n p x ≤ L x := by
    have hf := circleGap_eq_on_half hx.1.le (hx.2.trans hcut)
    have hE := cosHarmonic_logSin_power_envelope n hn1 x p (hf.symm ▸ hx.1) hp
    dsimp only at hE
    have hg := (le_div_iff₀ hn0).1 hx.2
    rw [hf, if_pos (by linarith : (n:ℝ)*x ≤ 1)] at hE
    exact hE
  have hR (x : ℝ) (hx : x ∈ Ioc (1/n:ℝ) (1/2)) : cosErrorPower n p x ≤ R x := by
    have hx0 := hcut0.trans hx.1
    have hf := circleGap_eq_on_half hx0.le hx.2
    have hE := cosHarmonic_logSin_power_envelope n hn1 x p (hf.symm ▸ hx0) hp
    dsimp only at hE
    have hg := (div_lt_iff₀ hn0).1 hx.1
    rw [hf, if_neg (not_le.mpr (by linarith : 1 < (n:ℝ)*x))] at hE
    exact hE
  have hnorm (x : ℝ) : ‖cosErrorPower n p x‖ = cosErrorPower n p x :=
    Real.norm_of_nonneg (by unfold cosErrorPower; positivity)
  have hiEl : IntervalIntegrable (cosErrorPower n p) volume 0 (1/n) := by
    apply hiL.mono_fun' (measurable_cosErrorPower n p).aestronglyMeasurable
    rw [uIoc_of_le hcut0.le]
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) (1/n)))] with x hx
    exact (hnorm x).trans_le (hL x hx)
  have hiEr : IntervalIntegrable (cosErrorPower n p) volume (1/n) (1/2) := by
    apply hiR.mono_fun' (measurable_cosErrorPower n p).aestronglyMeasurable
    rw [uIoc_of_le hcut]
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc (1/n:ℝ) (1/2)))] with x hx
    exact (hnorm x).trans_le (hR x hx)
  refine ⟨hiEl.trans hiEr, ?_⟩
  rw [← integral_add_adjacent_intervals hiEl hiEr]
  have eL := integral_mono_on_of_le_Ioo hcut0.le hiEl hiL (fun x hx => hL x ⟨hx.1,hx.2.le⟩)
  have eR := integral_mono_on_of_le_Ioo hcut hiEr hiR (fun x hx => hR x ⟨hx.1,hx.2.le⟩)
  have hsum := add_le_add eL eR
  change _ ≤ (∫ x in (0:ℝ)..(1/n), A*((n:ℝ)*x)^(-(1/2):ℝ)) + _ at hsum
  rw [intervalIntegral.integral_const_mul, rateNear_integral _ hn0] at hsum
  exact hsum

#print axioms cosErrorPower_half_split
end Stein61Rate

namespace Stein61Rate
open Stein61 MeasureTheory Set intervalIntegral

theorem cosHarmonic_reflect (n : ℕ) (x : ℝ) : cosHarmonic n (1-x) = cosHarmonic n x := by
  rw [show 1-x = -x+1 by ring, cosHarmonic_periodic n]
  unfold cosHarmonic
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show 2*Real.pi*(-x)*((j+1:ℕ):ℝ) = -(2*Real.pi*x*((j+1:ℕ):ℝ)) by ring, Real.cos_neg]

theorem cosErrorPower_reflect (n : ℕ) (p x : ℝ) :
    cosErrorPower n p (1-x) = cosErrorPower n p x := by
  unfold cosErrorPower
  rw [cosHarmonic_reflect, show Real.pi*(1-x) = Real.pi-Real.pi*x by ring, Real.sin_pi_sub]

theorem cosErrorPower_periodic (n : ℕ) (p : ℝ) :
    Function.Periodic (cosErrorPower n p) 1 := by
  intro x
  unfold cosErrorPower
  rw [cosHarmonic_periodic n, show Real.pi*(x+1) = Real.pi*x+Real.pi by ring,
    Real.sin_add_pi, abs_neg]

theorem cosErrorPower_integral_unit (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp : 0 < p) :
    IntervalIntegrable (cosErrorPower n p) volume 0 1 ∧
    (∫ x in (0:ℝ)..1, cosErrorPower n p x) =
      2*(∫ x in (0:ℝ)..(1/2), cosErrorPower n p x) := by
  have hL := (cosErrorPower_half_split n hn p hp).1
  have hR : IntervalIntegrable (cosErrorPower n p) volume (1/2) 1 := by
    have h := hL.symm.comp_sub_left 1
    simp_rw [cosErrorPower_reflect] at h
    norm_num at h
    exact h
  refine ⟨hL.trans hR, ?_⟩
  have he : (∫ x in (1/2:ℝ)..1, cosErrorPower n p x) =
      ∫ x in (0:ℝ)..(1/2), cosErrorPower n p x := by
    have h := integral_comp_sub_left (a := (1/2:ℝ)) (b := 1) (cosErrorPower n p) 1
    simp_rw [cosErrorPower_reflect] at h
    norm_num at h
    exact h
  rw [← integral_add_adjacent_intervals hL hR, he]
  ring

theorem cosErrorPower_p_moment_unit_upper (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p) :
    (∫ x in (0:ℝ)..1, cosErrorPower n p x) ≤
      2*((logSinRateConst+2*p)^p * (2/n) + 1/((n:ℝ)*(p-1))) := by
  rw [(cosErrorPower_integral_unit n hn p (by linarith)).2]
  have h := (cosErrorPower_half_split n hn p (by linarith)).2
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_left
    (h.trans (add_le_add le_rfl (rateFar_integral_le n p hnR hp))) (by norm_num)

theorem cosErrorPower_one_moment_unit_upper (n : ℕ) (hn : 2 ≤ n) :
    (∫ x in (0:ℝ)..1, cosErrorPower n 1 x) ≤
      2*((logSinRateConst+2) * (2/n) + Real.log n/n) := by
  rw [(cosErrorPower_integral_unit n hn 1 zero_lt_one).2]
  have h := (cosErrorPower_half_split n hn 1 zero_lt_one).2
  simp only [mul_one, Real.rpow_one, Real.rpow_neg_one] at h
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_left
    (h.trans (add_le_add le_rfl (rateFar_integral_one_le n hnR))) (by norm_num)


theorem cosErrorPower_integral_dilate (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp : 0 < p) (m : ℕ) :
    (∫ x : ℝ in 0..1, cosErrorPower n p (((m:ℝ)+1)*x)) =
      ∫ x : ℝ in 0..1, cosErrorPower n p x := by
  have hpos : (0:ℝ) < (m:ℝ)+1 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (cosErrorPower n p) hpos.ne']
  simp only [mul_zero,mul_one,smul_eq_mul]
  have hInt := (cosErrorPower_integral_unit n hn p hp).1
  have hi := (cosErrorPower_periodic n p).intervalIntegral_add_zsmul_eq ((m:ℤ)+1) 0
    ((cosErrorPower_periodic n p).intervalIntegrable₀ one_ne_zero hInt)
  simp only [zero_add, zsmul_eq_mul, mul_one,Int.cast_add,Int.cast_natCast,Int.cast_one] at hi
  rw [hi, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

#print axioms cosErrorPower_integral_dilate
#print axioms cosErrorPower_p_moment_unit_upper
#print axioms cosErrorPower_one_moment_unit_upper
end Stein61Rate

namespace Stein61Rate
open Stein61 Stein61Fourier Stein61Global Stein61AlmostEverywhere

noncomputable def cosTailError (n : ℕ) (y : ℝ) : ℝ :=
  cosHarmonic n y + Real.log (2*|Real.sin (Real.pi*y)|)

/-- Exact almost-everywhere decomposition of the centered error into dilated scalar tails. -/
theorem ae_centeredSine_error_eq_tail_series (n : ℕ) (hn : 0 < n) :
    ∀ᵐ x ∂unitLebesgue,
      centeredSine n x - rateLimit x = -(4/Real.pi)*∑' m : ℕ,
        sineWeight m * cosTailError n (((m:ℝ)+1)*x) := by
  filter_upwards [a_e_positive_gaps, a_e_summable_divisorLog] with x hg hd
  have hH := summable_weightedHarmonic n hn x
  have hL := summable_logSin_of_divisor x hg hd
  have he (m : ℕ) :
      sineWeight m * cosTailError n (((m:ℝ)+1)*x) =
        weightedHarmonic n x m + sineWeight m * Real.log (2*|Real.sin (Real.pi*((m:ℝ)+1)*x)|) := by
    unfold weightedHarmonic cosTailError
    rw [mul_add, show Real.pi*(((m:ℝ)+1)*x) = Real.pi*((m:ℝ)+1)*x by ring]
  simp_rw [he]
  rw [Summable.tsum_add hH hL, centeredSine_eq_weightedHarmonic, rateLimit]
  ring

#print axioms ae_centeredSine_error_eq_tail_series
end Stein61Rate

namespace Stein61Rate
open Stein61Fourier Stein61AlmostEverywhere MeasureTheory Filter
open scoped ENNReal

/-- Minkowski transfer from uniform scalar-tail bounds to the centered series. -/
theorem centered_error_eLpNorm_of_cosTail {q : ℝ≥0∞} (hq : 1 ≤ q) (n : ℕ) (hn : 0 < n)
    {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hb : ∀ m : ℕ, eLpNorm (fun x : ℝ => cosTailError n (((m:ℝ)+1)*x)) q unitLebesgue ≤ B) :
    eLpNorm (fun x : ℝ => centeredSine n x - rateLimit x) q unitLebesgue ≤
      ENNReal.ofReal (2/Real.pi) * B := by
  let _ : Fact (1 ≤ q) := ⟨hq⟩
  let a : ℕ → ℝ := sineWeight
  let f (m : ℕ) : ℝ → ℝ := fun x => a m * cosTailError n (((m:ℝ)+1)*x)
  have hC (m : ℕ) : eLpNorm (f m) q unitLebesgue ≤ ENNReal.ofReal (a m)*B := by
    change eLpNorm (a m • (fun x : ℝ => cosTailError n (((m:ℝ)+1)*x))) q unitLebesgue ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (sineWeight_nonneg m)]
    exact mul_le_mul_right (hb m) _
  have hf (m : ℕ) : MemLp (f m) q unitLebesgue := by
    refine ⟨?_, ?_⟩
    · apply Measurable.aestronglyMeasurable
      unfold f cosTailError Stein61.cosHarmonic
      fun_prop
    · exact (hC m).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB.lt_top)
  let F (m : ℕ) : Lp ℝ q unitLebesgue := (hf m).toLp (f m)
  have hsum : (∑' m : ℕ, ‖F m‖ₑ) ≤ ENNReal.ofReal (1/2)*B := by
    calc
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (a m)*B := by
        apply ENNReal.tsum_le_tsum
        intro m
        simpa only [F, Lp.enorm_toLp] using hC m
      _ = _ := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg sineWeight_nonneg summable_sineWeight,
          tsum_sineWeight_eq_half]
  have hfin : (∑' m : ℕ, ‖F m‖ₑ) ≠ ∞ :=
    (hsum.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB.lt_top)).ne
  have hsum_ae : ⇑(∑' m, F m) =ᵐ[unitLebesgue] fun x => ∑' m, f m x := by
    apply (Lp.coeFn_tsum hfin).trans
    have h : ∀ᵐ x ∂unitLebesgue, ∀ m, F m x = f m x := ae_all_iff.2 fun m => MemLp.coeFn_toLp (hf m)
    filter_upwards [h] with x hx
    exact tsum_congr hx
  have he : (fun x : ℝ => centeredSine n x - rateLimit x) =ᵐ[unitLebesgue]
      (-(4/Real.pi)) • ⇑(∑' m, F m) := by
    filter_upwards [ae_centeredSine_error_eq_tail_series n hn, hsum_ae] with x h hx
    rw [h]
    change _ = -(4/Real.pi) * _
    rw [hx]
  rw [eLpNorm_congr_ae he, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs,
    abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 4/Real.pi by positivity), ← Lp.enorm_def]
  calc
    _ ≤ ENNReal.ofReal (4/Real.pi) * (ENNReal.ofReal (1/2)*B) :=
      mul_le_mul_right (enorm_tsum_le_tsum_enorm.trans hsum) _
    _ = _ := by
      have hcoeff : (4/Real.pi)*(1/2) = 2/Real.pi := by ring
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 4/Real.pi), hcoeff]

#print axioms centered_error_eLpNorm_of_cosTail
end Stein61Rate

namespace Stein61Rate
open Stein61Fourier Stein61AlmostEverywhere MeasureTheory intervalIntegral Filter
open scoped ENNReal

theorem cosTailError_dilate_eLpNorm (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp : 0 < p) (m : ℕ) :
    eLpNorm (fun x : ℝ => cosTailError n (((m:ℝ)+1)*x)) (ENNReal.ofReal p) unitLebesgue =
      ENNReal.ofReal (∫ x in (0:ℝ)..1, cosErrorPower n p x) ^ (1/p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  have hpoint (x : ℝ) : ‖cosTailError n (((m:ℝ)+1)*x)‖ₑ ^ p =
      ENNReal.ofReal (|cosTailError n (((m:ℝ)+1)*x)|^p) := by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  simp_rw [hpoint]
  change (∫⁻ x : ℝ, ENNReal.ofReal (cosErrorPower n p (((m:ℝ)+1)*x)) ∂unitLebesgue) ^ (1/p) = _
  have hc : (0:ℝ) < (m:ℝ)+1 := by positivity
  have hh := ((cosErrorPower_periodic n p).intervalIntegrable₀ one_ne_zero
    (cosErrorPower_integral_unit n hn p hp).1 0 ((m:ℝ)+1)).comp_mul_left (c := (m:ℝ)+1)
  have hI : IntervalIntegrable (fun x : ℝ => cosErrorPower n p (((m:ℝ)+1)*x)) volume 0 1 := by
    simpa [hc.ne'] using hh
  have hfi : Integrable (fun x : ℝ => cosErrorPower n p (((m:ℝ)+1)*x)) unitLebesgue := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hI
    exact hI
  have hnon : 0 ≤ᵐ[unitLebesgue] fun x : ℝ => cosErrorPower n p (((m:ℝ)+1)*x) :=
    Eventually.of_forall fun x => by unfold cosErrorPower; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hnon]
  unfold unitLebesgue
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), cosErrorPower_integral_dilate n hn p hp m]

/-- Joint lower rate for all positive finite exponents, in the extended Lp norm. -/
theorem centered_error_eLpNorm_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ p : ℝ, 0 < p →
      (ENNReal.ofReal (c/n))^(1/p) ≤
        eLpNorm (fun x : ℝ => centeredSine n x - rateLimit x) (ENNReal.ofReal p) unitLebesgue := by
  obtain ⟨c,hc,hm⟩ := centeredSine_error_moment_lower
  refine ⟨c,hc,fun n hn p hp => ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  have hpoint (x : ℝ) : ‖centeredSine n x - rateLimit x‖ₑ ^ p =
      ENNReal.ofReal (|centeredSine n x - rateLimit x|^p) := by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  simp_rw [hpoint]
  exact ENNReal.rpow_le_rpow (hm n hn p hp.le) (by positivity)

/-- Upper norm rate O(n^(-1/p)) for every finite p>1. -/
theorem centered_error_eLpNorm_upper (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p) :
    eLpNorm (fun x : ℝ => centeredSine n x - rateLimit x) (ENNReal.ofReal p) unitLebesgue ≤
      ENNReal.ofReal (2/Real.pi) *
        (ENNReal.ofReal (2*((logSinRateConst+2*p)^p * (2/n) + 1/((n:ℝ)*(p-1))))) ^ (1/p) := by
  have hp0 : 0 < p := by linarith
  have hq : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le
  apply centered_error_eLpNorm_of_cosTail hq n (by omega)
  · exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne
  · intro m
    rw [cosTailError_dilate_eLpNorm n hn p hp0 m]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (cosErrorPower_p_moment_unit_upper n hn p hp)) (by positivity)

/-- L¹ upper error of order log(n)/n. The matching lower order is separate. -/
theorem centered_error_eLpNorm_one_upper (n : ℕ) (hn : 2 ≤ n) :
    eLpNorm (fun x : ℝ => centeredSine n x - rateLimit x) 1 unitLebesgue ≤
      ENNReal.ofReal (2/Real.pi) *
        ENNReal.ofReal (2*((logSinRateConst+2) * (2/n) + Real.log n/n)) := by
  apply centered_error_eLpNorm_of_cosTail le_rfl n (by omega) ENNReal.ofReal_ne_top
  intro m
  rw [← ENNReal.ofReal_one, cosTailError_dilate_eLpNorm n hn 1 zero_lt_one,
    one_div_one, ENNReal.rpow_one]
  exact ENNReal.ofReal_le_ofReal (cosErrorPower_one_moment_unit_upper n hn)

#print axioms centered_error_eLpNorm_lower
#print axioms centered_error_eLpNorm_upper
#print axioms centered_error_eLpNorm_one_upper
end Stein61Rate
