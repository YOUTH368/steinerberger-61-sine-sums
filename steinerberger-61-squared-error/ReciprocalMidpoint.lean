/- SPDX-License-Identifier: MIT -/
import ReciprocalSquareTail

set_option warningAsError true
open Filter
open scoped Topology
noncomputable section

namespace SineSquareTail

private theorem midpoint_local {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ (1/(t-1/2)-1/(t+1/2)) - 1/t^2 ∧
    (1/(t-1/2)-1/(t+1/2)) - 1/t^2 ≤
      1/(t-1/2)^3 - 1/(t+1/2)^3 := by
  have ha : 0 < t-1/2 := by linarith
  have hb : 0 < t+1/2 := by linarith
  have hc : 0 < t := by linarith
  have hd : 0 < t*2-1 := by linarith
  have he : 0 < t*2+1 := by linarith
  constructor
  · field_simp [hd, he, hc]; nlinarith
  · field_simp [hd, he, hc]; nlinarith [sq_nonneg t, sq_nonneg (t^2)]

private theorem midpoint_telescope (K : ℕ) (p : ℕ) (hp : 0 < p) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
      (1 / ((j : ℝ)+K-1/2)^p - 1 / ((j : ℝ)+K+1/2)^p))
      atTop (𝓝 (1 / ((K : ℝ)-1/2)^p)) := by
  let f (j : ℕ) := 1 / ((j : ℝ)+K-1/2)^p
  have ht : Tendsto f atTop (𝓝 0) := by
    have h : Tendsto (fun j : ℕ => (j : ℝ)+K-1/2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hp' : Tendsto (fun j : ℕ => ((j : ℝ)+K-1/2)^p) atTop atTop :=
      (tendsto_pow_atTop hp.ne').comp h
    simp only [f, one_div]
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hp'
  have hlim : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, (f j-f (j+1)))
      atTop (𝓝 (f 0)) := by
    simpa only [Finset.sum_range_sub', sub_zero] using tendsto_const_nhds.sub ht
  simpa only [f, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one] using
    hlim.congr (fun n => by simp only [f, Nat.cast_add, Nat.cast_one]; congr 1; funext; congr 1; ring)

theorem tail_midpoint_bounds {K : ℕ} (hK : 0 < K) :
    0 ≤ 1/((K : ℝ)-1/2) - tail K ∧
    1/((K : ℝ)-1/2) - tail K ≤ 1/((K : ℝ)-1/2)^3 := by
  have hs : Summable (fun j : ℕ => 1 / ((j : ℝ)+K)^2) := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
    have hz := h.comp_injective (fun i j hij =>
      Nat.add_right_cancel (m := K) hij : Function.Injective (fun i => i+K))
    change Summable (fun j : ℕ => 1 / (↑(j+K) : ℝ)^2) at hz
    simpa only [Nat.cast_add] using hz
  have h1 := midpoint_telescope K 1 (by decide)
  have h3 := midpoint_telescope K 3 (by decide)
  have hlim := h1.sub hs.hasSum.tendsto_sum_nat
  have hlim' : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
      ((1/((j : ℝ)+K-1/2)^1 - 1/((j : ℝ)+K+1/2)^1) - 1/((j : ℝ)+K)^2))
      atTop (𝓝 (1/((K:ℝ)-1/2)^1-tail K)) := by
    simpa only [Finset.sum_sub_distrib, tail] using hlim
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hlow : 0 ≤ 1/((K : ℝ)-1/2)^1-tail K := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim'
    exact Eventually.of_forall fun n => Finset.sum_nonneg fun j _ => by
      simpa only [pow_one] using (midpoint_local (t := (j : ℝ)+K) (by linarith [Nat.cast_nonneg (α := ℝ) j])).1
  have hhigh : 1/((K : ℝ)-1/2)^1-tail K ≤ 1/((K : ℝ)-1/2)^3 := by
    apply le_of_tendsto_of_tendsto hlim' h3
    exact Eventually.of_forall fun n => Finset.sum_le_sum fun j _ => by
      simpa only [pow_one] using (midpoint_local (t := (j : ℝ)+K) (by linarith [Nat.cast_nonneg (α := ℝ) j])).2
  simpa only [pow_one] using And.intro hlow hhigh

theorem real_cutoff_second_order {x : ℝ} (hx : 0 < x) :
    |tail (⌊x⌋₊+1) - (1/x + (x-(⌊x⌋₊:ℝ)-1/2)/x^2)| ≤ 9/x^3 := by
  let K := ⌊x⌋₊+1
  let q : ℝ := (K:ℝ)-1/2
  let δ := q-x
  have hK : 0 < K := by dsimp [K]; positivity
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hfx := Nat.floor_le hx.le
  have hxf := Nat.lt_floor_add_one x
  have hq : 0 < q := by dsimp [q]; linarith
  have hd : |δ| ≤ 1/2 := by
    apply abs_le.mpr
    dsimp [δ,q,K]
    push_cast
    constructor <;> linarith
  have hqx : x/2 ≤ q := by
    by_cases h : x ≤ 1
    · dsimp [q]; linarith
    · have hδ : -(1/2:ℝ) ≤ δ := (abs_le.mp hd).1
      dsimp [δ] at hδ
      linarith
  have hm := tail_midpoint_bounds hK
  change 0 ≤ 1/q-tail K ∧ 1/q-tail K ≤ 1/q^3 at hm
  have ha : |tail K-1/q| ≤ 1/q^3 := by
    rw [abs_of_nonpos (by linarith [hm.1])]
    linarith [hm.2]
  have he : 1/q-(1/x-δ/x^2)=δ^2/(q*x^2) := by
    unfold δ
    field_simp [hq.ne', hx.ne']
    ring
  have hd2 : δ^2 ≤ 1/4 := by
    have h := abs_le.mp hd
    nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]
  have hq3 : (x/2)^3 ≤ q^3 := pow_le_pow_left₀ (by positivity) hqx 3
  have hq3inv : 1/q^3 ≤ 8/x^3 := by
    have h := one_div_le_one_div_of_le (show 0 < (x/2)^3 by positivity) hq3
    calc
      _ ≤ 1/(x/2)^3 := h
      _ = _ := by ring_nf
  have hdq : δ^2/(q*x^2) ≤ (1/2)/x^3 := by
    calc
      _ ≤ (1/4)/(q*x^2) := div_le_div_of_nonneg_right hd2 (by positivity)
      _ ≤ (1/4)/((x/2)*x^2) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right hqx (by positivity))
      _ = _ := by ring_nf
  have htarget : 1/x+(x-(⌊x⌋₊:ℝ)-1/2)/x^2 = 1/x-δ/x^2 := by
    dsimp [δ,q,K]
    push_cast
    ring
  rw [htarget]
  change |tail K-(1/x-δ/x^2)| ≤ _
  calc
    _ = |(tail K-1/q)+(1/q-(1/x-δ/x^2))| := by ring_nf
    _ ≤ |tail K-1/q|+|1/q-(1/x-δ/x^2)| := abs_add_le _ _
    _ ≤ 1/q^3+δ^2/(q*x^2) := by
      rw [he, show |δ^2/(q*x^2)| = δ^2/(q*x^2) from
        abs_of_nonneg (div_nonneg (sq_nonneg δ) (mul_nonneg hq.le (sq_nonneg x)))]
      exact add_le_add ha le_rfl
    _ ≤ 8/x^3+(1/2)/x^3 := add_le_add hq3inv hdq
    _ ≤ 9/x^3 := by
      have h := div_le_div_of_nonneg_right (show (8+1/2:ℝ) ≤ 9 by norm_num)
        (show 0 ≤ x^3 by positivity)
      rwa [add_div] at h

#print axioms real_cutoff_second_order
#print axioms tail_midpoint_bounds
end SineSquareTail
