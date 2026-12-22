import Mathlib.Analysis.PSeries
import Mathlib.Tactic

open Filter Topology

namespace ShiftGrid

theorem sandwich_tsum (p d : ℕ → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hdlim : Tendsto d atTop (𝓝 0))
    (hlo : ∀ k, p (k+1) ≤ d k - d (k+1))
    (hhi : ∀ k, d k - d (k+1) ≤ p k) :
    Summable p ∧ d 0 ≤ ∑' k, p k ∧ (∑' k, p k) ≤ p 0 + d 0 := by
  let g : ℕ → ℝ := fun k => d k - d (k+1)
  have hg : ∀ k, 0 ≤ g k := fun k => (hp _).trans (hlo k)
  have hsum : HasSum g (d 0) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg hg _).2
    simp only [g, Finset.sum_range_sub']
    simpa using hdlim.const_sub (d 0)
  have hps : Summable (fun k => p (k+1)) :=
    hsum.summable.of_nonneg_of_le (fun k => hp _) hlo
  have hpp : Summable p := (summable_nat_add_iff 1).1 hps
  refine ⟨hpp, ?_, ?_⟩
  · rw [← hsum.tsum_eq]
    exact hsum.summable.tsum_le_tsum hhi hpp
  · rw [hpp.tsum_eq_zero_add]
    apply add_le_add_right
    rw [← hsum.tsum_eq]
    exact hps.tsum_le_tsum hlo hsum.summable

theorem affine_tendsto (a L : ℝ) (ha : 0 ≤ a) (hL : 0 < L) :
    Tendsto (fun k : ℕ => a + L * (k : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (fun k => ?_) (Tendsto.const_mul_atTop hL tendsto_natCast_atTop_atTop)
  linarith

theorem square_sandwich (a L : ℝ) (ha : 0 < a) (hL : 0 < L) :
    Summable (fun k : ℕ => 1 / (a + L * k)^2) ∧
    1/(L*a) ≤ (∑' k : ℕ, 1 / (a + L*k)^2) ∧
    (∑' k : ℕ, 1 / (a + L*k)^2) ≤ 1/a^2 + 1/(L*a) := by
  let p : ℕ → ℝ := fun k => 1 / (a+L*k)^2
  let d : ℕ → ℝ := fun k => 1 / (L * (a+L*k))
  have hpos : ∀ k : ℕ, 0 < a + L * k := fun k => by positivity
  have hlim : Tendsto d atTop (𝓝 0) := by
    have h := Tendsto.const_mul_atTop hL (affine_tendsto a L ha.le hL)
    simpa only [d, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h
  have hlo (k : ℕ) : p (k+1) ≤ d k - d (k+1) := by
    have hx := hpos k
    have hy := hpos (k+1)
    dsimp [p,d]
    push_cast
    rw [show a + L * ((k:ℝ)+1) = (a + L*k)+L by ring]
    have hxL : 0 < a+L*k+L := by positivity
    field_simp
    nlinarith
  have hhi (k : ℕ) : d k - d (k+1) ≤ p k := by
    have hx := hpos k
    dsimp [p,d]
    push_cast
    rw [show a + L * ((k:ℝ)+1) = (a + L*k)+L by ring]
    have hxL : 0 < a+L*k+L := by positivity
    field_simp
    nlinarith
  simpa [p,d] using sandwich_tsum p d (fun k => by dsimp [p]; positivity) hlim hlo hhi
theorem cube_point (x L : ℝ) (hx : 0 < x) (hL : 0 < L) :
    1/(x+L)^3 ≤ 1/(2*L*x^2)-1/(2*L*(x+L)^2) ∧
    1/(2*L*x^2)-1/(2*L*(x+L)^2) ≤ 1/x^3 := by
  have hxl : 0 < x+L := by positivity
  constructor <;> field_simp <;> nlinarith [sq_nonneg x, sq_nonneg L,
    mul_nonneg hx.le (sq_nonneg L), mul_nonneg hL.le (sq_nonneg x),
    mul_nonneg hL.le (sq_nonneg L)]

theorem cube_sandwich (a L : ℝ) (ha : 0 < a) (hL : 0 < L) :
    Summable (fun k : ℕ => 1 / (a + L * k)^3) ∧
    1/(2*L*a^2) ≤ (∑' k : ℕ, 1 / (a + L*k)^3) ∧
    (∑' k : ℕ, 1 / (a + L*k)^3) ≤ 1/a^3 + 1/(2*L*a^2) := by
  let p : ℕ → ℝ := fun k => 1 / (a+L*k)^3
  let d : ℕ → ℝ := fun k => 1 / (2*L*(a+L*k)^2)
  have hpos : ∀ k : ℕ, 0 < a + L * k := fun k => by positivity
  have hlim : Tendsto d atTop (𝓝 0) := by
    have hi : Tendsto (fun k : ℕ => (a+L*k)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (affine_tendsto a L ha.le hL)
    have him := (hi.pow 2).const_mul (1/(2*L))
    convert him using 1
    · ext k
      dsimp [d]
      field_simp [(hpos k).ne', hL.ne']
    · simp
  have hlo (k : ℕ) : p (k+1) ≤ d k - d (k+1) := by
    dsimp [p,d]
    push_cast
    rw [show a + L * ((k:ℝ)+1) = (a + L*k)+L by ring]
    exact (cube_point _ _ (hpos k) hL).1
  have hhi (k : ℕ) : d k - d (k+1) ≤ p k := by
    dsimp [p,d]
    push_cast
    rw [show a + L * ((k:ℝ)+1) = (a + L*k)+L by ring]
    exact (cube_point _ _ (hpos k) hL).2
  simpa [p,d] using sandwich_tsum p d (fun k => by dsimp [p]; positivity) hlim hlo hhi

theorem square_shifted_grid (F a L : ℝ) (hF : 0 < F) (hL : 0 < L)
    (hFa : F ≤ a) (haL : a ≤ F+L) :
    |(∑' k : ℕ, 1/(a+L*k)^2) - 1/(L*F)| ≤ 1/F^2 := by
  have ha : 0 < a := hF.trans_le hFa
  have h := square_sandwich a L ha hL
  have hb1 : 1/(L*F) - 1/F^2 ≤ 1/(L*a) := by
    have p : 0 < L*F := by positivity
    have q : 0 < L*a := by positivity
    have r : 0 < F^2 := by positivity
    field_simp
    nlinarith [mul_nonneg hF.le (sub_nonneg.mpr haL),
      mul_nonneg hL.le (sub_nonneg.mpr hFa)]
  have hb2 : 1/a^2 ≤ 1/F^2 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hb3 : 1/(L*a) ≤ 1/(L*F) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hFa hL.le)
  rw [abs_le]
  constructor <;> linarith [h.2.1, h.2.2]

theorem shifted_point (f h : ℝ) (hf : 0 < f) (hh : 2 * |h| ≤ f) :
    0 ≤ 1/(f*(f-h)) ∧
    1/(f*(f-h)) ≤ 2*(1/f^2) ∧
    |1/(f*(f-h))-1/f^2| ≤ 2*|h| * (1/f^3) := by
  have ha := abs_nonneg h
  have hh1 := le_abs_self h
  have hfh : 0 < f-h := by linarith
  have htemp : 0 < f*(f-h) := by positivity
  have hsq : 0 < f^2 := by positivity
  have hcub : 0 < f^3 := by positivity
  have heq : 1/(f*(f-h))-1/f^2 = h/(f^2*(f-h)) := by
    field_simp
    ring
  refine ⟨by positivity, ?_, ?_⟩
  · field_simp
    nlinarith [mul_nonneg hf.le (show 0 ≤ f-2*h by linarith)]
  · rw [heq, abs_div, abs_of_pos (show 0 < f^2*(f-h) by positivity)]
    field_simp
    nlinarith [mul_nonneg (abs_nonneg h) (show 0 ≤ f-2*h by linarith)]

theorem shifted_grid_error (F a L h : ℝ) (hF : 0 < F) (hL : 0 < L)
    (hFa : F ≤ a) (haL : a ≤ F+L) (hh : 2*|h| ≤ F) :
    Summable (fun k : ℕ => 1/((a+L*k)*(a+L*k-h))) ∧
    |(∑' k : ℕ, 1/((a+L*k)*(a+L*k-h))) - 1/(L*F)| ≤
      1/F^2+2*|h| * (1/F^3+1/(2*L*F^2)) := by
  have ha : 0 < a := hF.trans_le hFa
  let f : ℕ → ℝ := fun k => a+L*k
  let q : ℕ → ℝ := fun k => 1/(f k*(f k-h))
  let p : ℕ → ℝ := fun k => 1/(f k)^2
  let c : ℕ → ℝ := fun k => 1/(f k)^3
  have hb (k : ℕ) := shifted_point (f k) h (by dsimp [f]; positivity)
    (hh.trans (hFa.trans (by dsimp [f]; exact le_add_of_nonneg_right (by positivity))))
  have hp : Summable p := (square_sandwich a L ha hL).1
  have hc : Summable c := (cube_sandwich a L ha hL).1
  have hq : Summable q := (hp.mul_left 2).of_nonneg_of_le (fun k => (hb k).1) (fun k => (hb k).2.1)
  have hd : Summable (fun k => q k-p k) := hq.sub hp
  let K : ℝ := 2*|h|
  have hkc : Summable (fun k => K*c k) := hc.mul_left K
  have hbound1 (k : ℕ) : q k-p k ≤ K*c k :=
    (abs_le.mp (hb k).2.2).2
  have hbound2 (k : ℕ) : -(K*c k) ≤ q k-p k :=
    (abs_le.mp (hb k).2.2).1
  have ht1 := hd.tsum_le_tsum hbound1 hkc
  have ht2 := hkc.neg.tsum_le_tsum hbound2 hd
  rw [hq.tsum_sub hp, tsum_mul_left] at ht1
  rw [tsum_neg, hq.tsum_sub hp, tsum_mul_left] at ht2
  have hdiff : |(∑' k, q k)-(∑' k, p k)| ≤ K*(∑' k, c k) :=
    abs_le.mpr ⟨ht2,ht1⟩
  have hsq := square_shifted_grid F a L hF hL hFa haL
  have hcu := (cube_sandwich a L ha hL).2.2
  have hc1 : 1/a^3 ≤ 1/F^3 :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hc2 : 1/(2*L*a^2) ≤ 1/(2*L*F^2) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hcu' : (∑' k, c k) ≤ 1/F^3+1/(2*L*F^2) := by
    dsimp [c]
    linarith
  have hfin := abs_sub_le (∑' k, q k) (∑' k, p k) (1/(L*F))
  refine ⟨hq, ?_⟩
  change |(∑' k, q k) - 1/(L*F)| ≤ _
  have hmul := mul_le_mul_of_nonneg_left hcu' (show 0 ≤ K by dsimp [K]; positivity)
  change |(∑' k, p k)-1/(L*F)| ≤ _ at hsq
  dsimp [K] at hdiff hmul
  linarith
theorem scaled_shifted_grid_error (n P M g F a L h : ℝ)
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hg : 0 < g) (hgM : g ≤ M)
    (hL : 0 < L) (hP : P = L*g) (hPM : P ≤ M^2)
    (hF : n ≤ F) (hFn : |F-M*n| ≤ |h|) (hh : 2*|h| ≤ n)
    (ha : F ≤ a) (haL : a ≤ F+L) :
    |n*P*(∑' k : ℕ, 1/((a+L*k)*(a+L*k-h))) - g/M| ≤
      (8+6*|h|)/n := by
  have hn' : 0 < n := by linarith
  have hM' : 0 < M := by linarith
  have hF' : 0 < F := hn'.trans_le hF
  have hP' : 0 < P := by rw [hP]; positivity
  have hMF : M*n ≤ 2*F := by
    have hdiff := (abs_le.mp hFn).1
    linarith
  have hM2 : (M*n)^2 ≤ (2*F)^2 := by gcongr
  let A := n*P/F^2
  have hA : A ≤ 4/n := by
    dsimp [A]
    have h1 := mul_le_mul_of_nonneg_left hPM (sq_nonneg n)
    apply (div_le_div_iff₀ (by positivity) hn').2
    calc
      n*P*n = n^2*P := by ring
      _ ≤ n^2*M^2 := h1
      _ = (M*n)^2 := by ring
      _ ≤ (2*F)^2 := hM2
      _ = 4*F^2 := by ring
  have hB : 2*|h| / F ≤ 1 := by
    apply (div_le_iff₀ hF').2
    linarith
  have hC : n*g/F^2 ≤ 4/n := by
    apply (div_le_div_iff₀ (by positivity) hn').2
    have hM1 : M ≤ M^2 := by nlinarith
    have hgM2 : g ≤ M^2 := hgM.trans hM1
    calc
      n*g*n = n^2*g := by ring
      _ ≤ n^2*M^2 := mul_le_mul_of_nonneg_left hgM2 (sq_nonneg n)
      _ = (M*n)^2 := by ring
      _ ≤ (2*F)^2 := hM2
      _ = 4*F^2 := by ring
  let S := ∑' k : ℕ, 1/((a+L*k)*(a+L*k-h))
  have hraw := (shifted_grid_error F a L h hF' hL ha haL (hh.trans hF)).2
  have hraw' := mul_le_mul_of_nonneg_left hraw (show 0 ≤ n*P by positivity)
  have hrewrite : n*P*(1/F^2+2*|h| * (1/F^3+1/(2*L*F^2))) =
      A*(1+2*|h| /F) + |h| * (n*g/F^2) := by
    dsimp [A]
    rw [hP]
    field_simp
    ring
  have hbase : n*P*(1/(L*F)) = n*g/F := by rw [hP]; field_simp
  have hfirst : |n*P*S - n*g/F| ≤ 8/n+4*|h| /n := by
    have hleft : |n*P*S - n*g/F| = n*P*|S-1/(L*F)| := by
      rw [← hbase, ← mul_sub, abs_mul, abs_of_pos (show 0 < n*P by positivity)]
    rw [hleft]
    change n*P*|S-1/(L*F)| ≤ _ at hraw'
    rw [hrewrite] at hraw'
    have hAA : A*(1+2*|h| /F) ≤ (4/n)*2 :=
      mul_le_mul hA (by linarith) (by positivity) (by positivity)
    have hCC : |h| * (n*g/F^2) ≤ |h| * (4/n) :=
      mul_le_mul_of_nonneg_left hC (abs_nonneg h)
    calc
      _ ≤ A*(1+2*|h| /F) + |h| * (n*g/F^2) := hraw'
      _ ≤ (4/n)*2 + |h| * (4/n) := add_le_add hAA hCC
      _ = 8/n+4*|h| /n := by ring
  have hsecond : |n*g/F-g/M| ≤ 2*|h| /n := by
    have heq : n*g/F-g/M = g*(M*n-F)/(F*M) := by field_simp
    rw [heq, abs_div, abs_mul, abs_of_pos hg, abs_of_pos (show 0 < F*M by positivity),
      abs_sub_comm]
    have hh' : g*|F-M*n| ≤ M*|h| :=
      mul_le_mul hgM hFn (abs_nonneg _) hM'.le
    calc
      g*|F-M*n|/(F*M) ≤ M*|h| /(F*M) :=
        div_le_div_of_nonneg_right hh' (by positivity)
      _ = |h| /F := by field_simp
      _ ≤ |h| /n := div_le_div_of_nonneg_left (abs_nonneg h) hn' hF
      _ ≤ 2*|h| /n := by gcongr; linarith [abs_nonneg h]
  calc
    _ ≤ |n*P*S - n*g/F| + |n*g/F - g/M| := abs_sub_le _ _ _
    _ ≤ (8/n+4*|h| /n) + 2*|h| /n := add_le_add hfirst hsecond
    _ = (8+6*|h|)/n := by ring
#print axioms scaled_shifted_grid_error
#print axioms square_sandwich
#print axioms cube_sandwich
#print axioms square_shifted_grid
#print axioms shifted_grid_error
end ShiftGrid
