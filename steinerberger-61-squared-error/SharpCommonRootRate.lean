/- SPDX-License-Identifier: MIT -/
import SharpCommonCellOffdiagJoined
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
open Filter MeasureTheory Set intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail

/-- Quantitative common-root large-window O(1/n) bound for the actual
distinct-mode pair, with a Lipschitz test zero at the common root. -/
theorem common_actual_large_window_rate (ψ : ℝ→ℝ) (L : NNReal)
    (n a b : ℕ) (hn : 2≤n) (ha : 0<a) (hb : 0<b) (hab : a≠b)
    (v : ℝ) (hcut : 1/(n:ℝ)≤v) (hva : (a:ℝ)*v≤1/2) (hvb : (b:ℝ)*v≤1/2)
    (hψ : LipschitzWith L ψ) (hroot : ψ 0=0) :
    |(n:ℝ)*(∫ x in (1/(n:ℝ))..v,ψ x*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x))| ≤
    ((L:ℝ)*((1/(4*(a:ℝ)*b)+Real.pi/(4*(a:ℝ)*b))/(4*Real.pi) +
       (1/(16*(a:ℝ)^2*b)+1/(32*(a:ℝ)*b^2))))/(n:ℝ) := by
  let W := abelW n
  let W' := abelW (n+1)
  let K : ℝ := 1/(4*(a:ℝ)*b)+Real.pi/(4*(a:ℝ)*b)
  let C : ℝ := 1/(16*(a:ℝ)^2*b)+1/(32*(a:ℝ)*b^2)
  let N : ℝ := (2*(n:ℝ)+1)*Real.pi
  let q : ℝ := 1/(n:ℝ)
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have haR : (1:ℝ)≤a := by exact_mod_cast ha
  have hbR : (1:ℝ)≤b := by exact_mod_cast hb
  have hq : 0<q := by positivity
  have hv : 0<v := hq.trans_le hcut
  have hN : 0<N := by dsimp [N]; positivity
  have hK : 0≤K := by dsimp [K]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  have hW : 0<W := abelW_pos n
  have hW' : 0<W' := abelW_pos (n+1)
  have hWle : W≤1/(n:ℝ) := by
    unfold W abelW
    exact one_div_le_one_div_of_le hn0 (by linarith)
  have hW'le : W'≤1/(n:ℝ) := by
    unfold W' abelW
    push_cast
    exact one_div_le_one_div_of_le hn0 (by linarith)
  have hWsq : (n:ℝ)^2*W^2≤1 := by
    have hh : (n:ℝ)*W≤1 := by
      have hh := mul_le_mul_of_nonneg_left hWle hn0.le
      simpa [hn0.ne'] using hh
    nlinarith [mul_le_mul hh hh (by positivity : 0≤(n:ℝ)*W) (by norm_num : (0:ℝ)≤1)]
  have hdiff : (1:ℝ)≤|(a:ℝ)-b| := by
    rcases lt_or_gt_of_ne hab with hh|hh
    · have ht : (a:ℝ)+1≤b := by exact_mod_cast (Nat.succ_le_of_lt hh)
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have ht : (b:ℝ)+1≤a := by exact_mod_cast (Nat.succ_le_of_lt hh)
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hsum : (1:ℝ)≤|(a:ℝ)+b| := by rw [abs_of_nonneg (by positivity)]; linarith
  have hNq : 2*Real.pi≤N*q := by
    unfold N q
    rw [mul_one_div]
    apply (le_div_iff₀ hn0).2
    nlinarith [Real.pi_pos]
  have hden (z : ℝ) (hz : 1≤|z|) : 2*Real.pi≤|N*z| *q := by
    rw [abs_mul,abs_of_pos hN]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hN.le) hq.le]
  have hminus : 2*((L:ℝ)*K)/(|N*((a:ℝ)-b)| *q)≤(L:ℝ)*K/Real.pi := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<2*Real.pi) (hden _ hdiff)).trans_eq ?_
    ring
  have hplus : 2*((L:ℝ)*K)/(|N*((a:ℝ)+b)| *q)≤(L:ℝ)*K/Real.pi := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<2*Real.pi) (hden _ hsum)).trans_eq ?_
    ring
  have hlead : (n:ℝ)*W^2/8*
       (2*((L:ℝ)*K)/(|N*((a:ℝ)-b)| *q)+2*((L:ℝ)*K)/(|N*((a:ℝ)+b)| *q))
       ≤ ((L:ℝ)*K/(4*Real.pi))/(n:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (add_le_add hminus hplus) (by positivity)).trans ?_
    have hNw : (n:ℝ)*W^2≤1/(n:ℝ) := by
      apply (le_div_iff₀ hn0).2
      nlinarith
    calc
      _ = ((n:ℝ)*W^2)*((L:ℝ)*K/(4*Real.pi)) := by ring
      _ ≤ (1/(n:ℝ))*((L:ℝ)*K/(4*Real.pi)) := mul_le_mul_of_nonneg_right hNw (by positivity)
      _ = _ := by ring
  have hrem : (n:ℝ)*((L:ℝ)*W^2*W'*C*(1/q-1/v))≤((L:ℝ)*C)/(n:ℝ) := by
    have hqinv : 1/q=(n:ℝ) := by dsimp [q]; simp [one_div]
    rw [hqinv]
    have hh : (n:ℝ)-1/v≤n := by linarith [show 0≤1/v by positivity]
    have hB : (n:ℝ)*((L:ℝ)*W^2*W'*C*((n:ℝ)-1/v))≤(n:ℝ)^2*W^2*W'*((L:ℝ)*C) := by
      have h := mul_le_mul_of_nonneg_left hh (show 0≤(n:ℝ)*((L:ℝ)*W^2*W'*C) by positivity)
      calc
        _ = ((n:ℝ)*((L:ℝ)*W^2*W'*C))*((n:ℝ)-1/v) := by ring
        _ ≤ (n:ℝ)*((L:ℝ)*W^2*W'*C)*(n:ℝ) := h
        _ = _ := by ring
    refine hB.trans ?_
    have h := mul_le_mul hWsq hW'le hW'.le (by norm_num : (0:ℝ)≤1)
    calc
      _ ≤ (1*(1/(n:ℝ)))*((L:ℝ)*C) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  have h := common_actual_product_bound ψ L n a b ha hb hab q v hq hcut hva hvb hψ hroot
  refine h.trans ?_
  change (n:ℝ)*W^2/8*
       (2*((L:ℝ)*K)/(|N*((a:ℝ)-b)| *q)+2*((L:ℝ)*K)/(|N*((a:ℝ)+b)| *q))+
    (n:ℝ)*((L:ℝ)*W^2*W'*C*(1/q-1/v))≤_
  exact (add_le_add hlead hrem).trans_eq (by dsimp [K,C]; ring)

#print axioms common_actual_large_window_rate
end SineSharpLower
