/- SPDX-License-Identifier: MIT -/
import CenteredSecondJoined
set_option warningAsError true
noncomputable section
open Filter
open scoped Topology
namespace SineSquareTail

def thirdTailApprox (x : ℝ) : ℝ := 1/x + 1/(2*x^2) + 1/(6*x^3)

theorem thirdTail_telescope_step {t : ℝ} (ht : 0 < t) :
    thirdTailApprox t - thirdTailApprox (t+1)-1/t^2 =
      1/(6*t^3*(t+1)^3) := by
  have ht1 : 0 < t+1 := by positivity
  unfold thirdTailApprox
  field_simp
  ring

private theorem thirdTail_step_bound {t : ℝ} (ht : 0 < t) :
    0 ≤ thirdTailApprox t-thirdTailApprox (t+1)-1/t^2 ∧
    thirdTailApprox t-thirdTailApprox (t+1)-1/t^2 ≤ 1/t^5-1/(t+1)^5 := by
  rw [thirdTail_telescope_step ht]
  constructor
  · positivity
  · have ht1 : 0 < t+1 := by positivity
    field_simp
    nlinarith [pow_nonneg ht.le 2, pow_nonneg ht.le 3, pow_nonneg ht.le 4]

private theorem recip_pow_tendsto (K : ℕ) (p : ℕ) (hp : 0 < p) :
    Tendsto (fun j : ℕ => 1/((j:ℝ)+K)^p) atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => (j:ℝ)+K) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hp' := (tendsto_pow_atTop hp.ne').comp h
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hp'

private theorem thirdTailApprox_tendsto (K : ℕ) :
    Tendsto (fun j : ℕ => thirdTailApprox ((j:ℝ)+K)) atTop (𝓝 0) := by
  have h1 := recip_pow_tendsto K 1 (by decide)
  have h2 := (recip_pow_tendsto K 2 (by decide)).const_mul (1/2:ℝ)
  have h3 := (recip_pow_tendsto K 3 (by decide)).const_mul (1/6:ℝ)
  have h := (h1.add h2).add h3
  convert h using 1
  · funext j
    unfold thirdTailApprox
    rw [pow_one]
    simp only [one_div, mul_inv_rev]
    ring
  · ring

theorem thirdTailApprox_bounds {K : ℕ} (hK : 0 < K) :
    0 ≤ thirdTailApprox (K:ℝ)-tail K ∧
    thirdTailApprox (K:ℝ)-tail K ≤ 1/(K:ℝ)^5 := by
  let f (j : ℕ) := thirdTailApprox ((j:ℝ)+K)
  let g (j : ℕ) := 1/((j:ℝ)+K)^5
  let e (j : ℕ) := f j-f (j+1)-1/((j:ℝ)+K)^2
  have hs : Summable (fun j : ℕ => 1/((j:ℝ)+K)^2) := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
    have hz := h.comp_injective (fun i j hij =>
      Nat.add_right_cancel (m := K) hij : Function.Injective (fun i => i+K))
    change Summable (fun j : ℕ => 1 / (↑(j+K) : ℝ)^2) at hz
    simpa only [Nat.cast_add] using hz
  have hF : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, (f j-f (j+1)))
      atTop (𝓝 (f 0)) := by
    have hh : Tendsto (fun n : ℕ => f 0-f n) atTop (𝓝 (f 0-0)) :=
      tendsto_const_nhds.sub (thirdTailApprox_tendsto K)
    simpa only [Finset.sum_range_sub', sub_zero] using hh
  have hG : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, (g j-g (j+1)))
      atTop (𝓝 (g 0)) := by
    have hh : Tendsto (fun n : ℕ => g 0-g n) atTop (𝓝 (g 0-0)) :=
      tendsto_const_nhds.sub (recip_pow_tendsto K 5 (by decide))
    simpa only [Finset.sum_range_sub', sub_zero] using hh
  have hE : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, e j)
      atTop (𝓝 (f 0-tail K)) := by
    simpa only [e,Finset.sum_sub_distrib,tail] using hF.sub hs.hasSum.tendsto_sum_nat
  have hstep (j : ℕ) : 0 ≤ e j ∧ e j ≤ g j-g (j+1) := by
    have hk : (0:ℝ) < K := by exact_mod_cast hK
    have h := thirdTail_step_bound (show 0 < (j:ℝ)+K by positivity)
    dsimp [e,f,g]
    push_cast
    rw [show (j:ℝ)+1+K = (j:ℝ)+K+1 by ring]
    exact h
  have hlo : 0 ≤ f 0-tail K := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hE
    exact Eventually.of_forall fun n => Finset.sum_nonneg fun j _ => (hstep j).1
  have hhi : f 0-tail K ≤ g 0 := by
    apply le_of_tendsto_of_tendsto hE hG
    exact Eventually.of_forall fun n => Finset.sum_le_sum fun j _ => (hstep j).2
  simpa only [f,g,Nat.cast_zero,zero_add] using And.intro hlo hhi

theorem thirdTailApprox_shift_bound {x δ : ℝ} (hx : 1 ≤ x)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    |thirdTailApprox (x+δ)-
      (1/x+(1/2-δ)/x^2+(δ^2-δ+1/6)/x^3)| ≤ 6/x^4 := by
  have hx0 : 0 < x := by linarith
  have hs : 0 < x+δ := by linarith
  have hdX : δ ≤ x := hδ1.trans hx
  have hxS : x ≤ x+δ := by linarith
  have hδ2 : δ^2 ≤ 1 := by nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδ1)]
  have hδ3 : δ^3 ≤ 1 := by simpa using pow_le_pow_left₀ hδ hδ1 3
  have he1 : 1/(x+δ) - (1/x-δ/x^2+δ^2/x^3) = -(δ^3/(x^3*(x+δ))) := by
    field_simp
    ring
  have he2 : 1/(2*(x+δ)^2)-(1/(2*x^2)-δ/x^3) = δ^2*(3*x+2*δ)/(2*x^3*(x+δ)^2) := by
    field_simp
    ring
  have he3 : 1/(6*(x+δ)^3)-1/(6*x^3) = -(δ*(3*x^2+3*x*δ+δ^2)/(6*x^3*(x+δ)^3)) := by
    field_simp
    ring
  have h1 : |1/(x+δ)-(1/x-δ/x^2+δ^2/x^3)| ≤ 1/x^4 := by
    rw [he1,abs_neg,abs_of_nonneg (by positivity)]
    calc
      _ ≤ 1/(x^3*(x+δ)) := div_le_div_of_nonneg_right hδ3 (by positivity)
      _ ≤ 1/(x^3*x) := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hxS (by positivity))
      _ = _ := by ring
  have h2 : |1/(2*(x+δ)^2)-(1/(2*x^2)-δ/x^3)| ≤ (5/2)/x^4 := by
    rw [he2,abs_of_nonneg (by positivity)]
    have hnum : δ^2*(3*x+2*δ) ≤ 5*x := by
      have h := mul_le_mul_of_nonneg_right hδ2 (show 0 ≤ 3*x+2*δ by positivity)
      nlinarith
    calc
      _ ≤ (5*x)/(2*x^3*(x+δ)^2) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (5*x)/(2*x^3*x^2) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hxS 2) (by positivity))
      _ = _ := by field_simp
  have h3 : |1/(6*(x+δ)^3)-1/(6*x^3)| ≤ (7/6)/x^4 := by
    rw [he3,abs_neg,abs_of_nonneg (by positivity)]
    have hnum : δ*(3*x^2+3*x*δ+δ^2) ≤ 7*x^2 := by
      have h := mul_le_mul_of_nonneg_right hδ1 (show 0 ≤ 3*x^2+3*x*δ+δ^2 by positivity)
      have h' : δ^2 ≤ x^2 := pow_le_pow_left₀ hδ hdX 2
      have h'' := mul_le_mul_of_nonneg_left hdX hx0.le
      nlinarith
    calc
      _ ≤ (7*x^2)/(6*x^3*(x+δ)^3) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (7*x^2)/(6*x^3*x^3) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hxS 3) (by positivity))
      _ = _ := by field_simp
  have hE : thirdTailApprox (x+δ)-
      (1/x+(1/2-δ)/x^2+(δ^2-δ+1/6)/x^3) =
        (1/(x+δ)-(1/x-δ/x^2+δ^2/x^3))+
        (1/(2*(x+δ)^2)-(1/(2*x^2)-δ/x^3))+
        (1/(6*(x+δ)^3)-1/(6*x^3)) := by
    unfold thirdTailApprox
    ring
  rw [hE]
  calc
    _ ≤ |1/(x+δ)-(1/x-δ/x^2+δ^2/x^3)|+
        |1/(2*(x+δ)^2)-(1/(2*x^2)-δ/x^3)|+
        |1/(6*(x+δ)^3)-1/(6*x^3)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 1/x^4+(5/2)/x^4+(7/6)/x^4 := add_le_add (add_le_add h1 h2) h3
    _ = (1+5/2+7/6)/x^4 := by ring
    _ ≤ 6/x^4 := div_le_div_of_nonneg_right (by norm_num) (by positivity)

def thirdCutoffDelta (x : ℝ) : ℝ := (⌊x⌋₊ : ℝ)+1-x

def thirdCutoffApprox (x : ℝ) : ℝ :=
  let δ := thirdCutoffDelta x
  1/x+(1/2-δ)/x^2+(δ^2-δ+1/6)/x^3

private theorem thirdCutoffDelta_bounds {x : ℝ} (hx : 0 < x) :
    0 ≤ thirdCutoffDelta x ∧ thirdCutoffDelta x ≤ 1 := by
  unfold thirdCutoffDelta
  have h1 := Nat.floor_le hx.le
  have h2 := Nat.lt_floor_add_one x
  constructor <;> linarith

theorem real_cutoff_third_order_ge_one {x : ℝ} (hx : 1 ≤ x) :
    |tail (⌊x⌋₊+1)-thirdCutoffApprox x| ≤ 7/x^4 := by
  let K := ⌊x⌋₊+1
  let δ := thirdCutoffDelta x
  have hx0 : 0 < x := by linarith
  have hδ := thirdCutoffDelta_bounds hx0
  have hK : 0 < K := by dsimp [K]; positivity
  have hKx : (K:ℝ) = x+δ := by dsimp [K,δ,thirdCutoffDelta]; push_cast; ring
  have hxK : x ≤ (K:ℝ) := by rw [hKx]; linarith [hδ.1]
  have hB := thirdTailApprox_bounds hK
  have h1 : |tail K-thirdTailApprox (K:ℝ)| ≤ 1/x^4 := by
    rw [abs_of_nonpos (by linarith [hB.1])]
    have hb : 1/(K:ℝ)^5 ≤ 1/x^5 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hx0.le hxK 5)
    have hp : x^4 ≤ x^5 := by
      have h := mul_le_mul_of_nonneg_left hx (pow_nonneg hx0.le 4)
      simpa only [mul_one,pow_succ] using h
    have hc : 1/x^5 ≤ 1/x^4 := one_div_le_one_div_of_le (by positivity) hp
    linarith [hB.2]
  have h2 : |thirdTailApprox (K:ℝ)-thirdCutoffApprox x| ≤ 6/x^4 := by
    rw [hKx]
    exact thirdTailApprox_shift_bound hx hδ.1 hδ.2
  change |tail K-thirdCutoffApprox x| ≤ _
  calc
    _ = |(tail K-thirdTailApprox (K:ℝ))+(thirdTailApprox (K:ℝ)-thirdCutoffApprox x)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ 1/x^4+6/x^4 := add_le_add h1 h2
    _ = _ := by ring

theorem real_cutoff_third_order_all {x : ℝ} (hx : 0 < x) :
    |tail (⌊x⌋₊+1)-thirdCutoffApprox x| ≤ 10/x^3 := by
  let δ := thirdCutoffDelta x
  have hδ := thirdCutoffDelta_bounds hx
  let B := δ^2-δ+1/6
  have hB : |B| ≤ 1 := by
    dsimp [B]
    apply abs_le.mpr
    constructor <;> nlinarith [hδ.1,hδ.2,mul_nonneg hδ.1 (sub_nonneg.mpr hδ.2)]
  let T := 1/x+(x-(⌊x⌋₊:ℝ)-1/2)/x^2
  have he : thirdCutoffApprox x = T+B/x^3 := by
    dsimp [thirdCutoffApprox,T,B,δ,thirdCutoffDelta]
    ring
  have h2 : |B/x^3| ≤ 1/x^3 := by
    rw [abs_div,abs_of_pos (pow_pos hx 3)]
    exact div_le_div_of_nonneg_right hB (by positivity)
  rw [he,show tail (⌊x⌋₊+1)-(T+B/x^3)=(tail (⌊x⌋₊+1)-T)+(-(B/x^3)) by ring]
  calc
    _ ≤ |tail (⌊x⌋₊+1)-T|+|-(B/x^3)| := abs_add_le _ _
    _ ≤ 9/x^3+1/x^3 := by rw [abs_neg]; exact add_le_add (real_cutoff_second_order hx) h2
    _ = _ := by ring

theorem thirdCutoffApprox_eq (x : ℝ) :
    thirdCutoffApprox x = 1/x+(x-(⌊x⌋₊:ℝ)-1/2)/x^2+
      ((x-(⌊x⌋₊:ℝ)-1/2)^2-1/12)/x^3 := by
  unfold thirdCutoffApprox thirdCutoffDelta
  dsimp only
  ring

theorem real_cutoff_third_order {x : ℝ} (hx : 1 ≤ x) :
    |tail (⌊x⌋₊+1) - (1/x+(x-(⌊x⌋₊:ℝ)-1/2)/x^2+
      ((x-(⌊x⌋₊:ℝ)-1/2)^2-1/12)/x^3)| ≤ 7/x^4 := by
  rw [← thirdCutoffApprox_eq]
  exact real_cutoff_third_order_ge_one hx

theorem real_cutoff_third_order_global {x : ℝ} (hx : 0 < x) :
    |tail (⌊x⌋₊+1) - (1/x+(x-(⌊x⌋₊:ℝ)-1/2)/x^2+
      ((x-(⌊x⌋₊:ℝ)-1/2)^2-1/12)/x^3)| ≤ 10/x^3 := by
  rw [← thirdCutoffApprox_eq]
  exact real_cutoff_third_order_all hx

#print axioms real_cutoff_third_order
#print axioms real_cutoff_third_order_global
#print axioms thirdTailApprox_bounds
#print axioms real_cutoff_third_order_ge_one
#print axioms real_cutoff_third_order_all
end SineSquareTail
