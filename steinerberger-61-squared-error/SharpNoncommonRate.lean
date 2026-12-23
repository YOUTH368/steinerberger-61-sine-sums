/- SPDX-License-Identifier: MIT -/
import SharpNoncommonActual
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail

/-- Specialization of the explicit simple-root model and remainder bounds
at the natural cutoff r+1/n. Uniform in the bounded Lipschitz test. -/
theorem noncommon_actual_large_window_rate (ψ : ℝ→ℝ) (L : NNReal)
    (n a b : ℕ) (hn : 2≤n) (ha : 0<a) (hb : 0<b) (hab : a≠b)
    (P Q G r v : ℝ) (hP : 0<P) (hQ : 0<Q) (hcut : r+1/(n:ℝ)≤v) (hv : v-r≤1)
    (hs : ∀ x∈Icc (r+1/(n:ℝ)) v, P*(x-r)≤circleGap ((a:ℝ)*x) ∧ Q≤circleGap ((b:ℝ)*x))
    (hψ : LipschitzWith L ψ) (hψval : ∀ x, |ψ x|≤G) :
    let A := G*(1/((2*P)*(2*Q)))+(L:ℝ)*(1/((2*P)*(2*Q)))+
      G*(Real.pi*(a:ℝ)/((2*P)^2*(2*Q))+Real.pi*(b:ℝ)/((2*P)*(2*Q)^2))
    |(n:ℝ)*(∫ x in (r+1/(n:ℝ))..v, ψ x*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x))|
      ≤ (A/(4*Real.pi)+G*(1/(16*P^2*Q)+1/(32*P*Q^2)))/(n:ℝ) := by
  dsimp only
  let A := G*(1/((2*P)*(2*Q)))+(L:ℝ)*(1/((2*P)*(2*Q)))+
      G*(Real.pi*(a:ℝ)/((2*P)^2*(2*Q))+Real.pi*(b:ℝ)/((2*P)*(2*Q)^2))
  let C := G*(1/(16*P^2*Q)+1/(32*P*Q^2))
  let W := abelW n
  let W' := abelW (n+1)
  let N : ℝ := (2*(n:ℝ)+1)*Real.pi
  let q : ℝ := 1/(n:ℝ)
  have hG := (abs_nonneg (ψ 0)).trans (hψval 0)
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have haR : (1:ℝ)≤a := by exact_mod_cast ha
  have hbR : (1:ℝ)≤b := by exact_mod_cast hb
  have hq : 0<q := by positivity
  have hN : 0<N := by dsimp [N]; positivity
  have hA : 0≤A := by dsimp [A]; positivity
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
  have hpm (z : ℝ) (hz : 1≤|z|) : 2*A/(|N*z| *q)≤A/Real.pi := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<2*Real.pi) (hden _ hz)).trans_eq ?_
    ring
  have hlead : (n:ℝ)*W^2/8*(2*A/(|N*((a:ℝ)-b)| *q)+2*A/(|N*((a:ℝ)+b)| *q))≤(A/(4*Real.pi))/(n:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (add_le_add (hpm _ hdiff) (hpm _ hsum)) (by positivity)).trans ?_
    have hNw : (n:ℝ)*W^2≤1/(n:ℝ) := by
      apply (le_div_iff₀ hn0).2
      nlinarith
    calc
      _ = ((n:ℝ)*W^2)*(A/(4*Real.pi)) := by ring
      _ ≤ (1/(n:ℝ))*(A/(4*Real.pi)) := mul_le_mul_of_nonneg_right hNw (by positivity)
      _ = _ := by ring
  have hvr : 0<v-r := by linarith [hq]
  have hrem : (n:ℝ)*(G*W^2*W'*(1/(16*P^2*Q)+1/(32*P*Q^2))*(1/q-1/(v-r)))≤C/(n:ℝ) := by
    have hqinv : 1/q=(n:ℝ) := by dsimp [q]; simp [one_div]
    rw [hqinv]
    have hh : (n:ℝ)-1/(v-r)≤n := by linarith [show 0≤1/(v-r) by positivity]
    have hB : (n:ℝ)*(G*W^2*W'*(1/(16*P^2*Q)+1/(32*P*Q^2))*((n:ℝ)-1/(v-r)))≤(n:ℝ)^2*W^2*W'*C := by
      calc
        _ = ((n:ℝ)*(G*W^2*W'*(1/(16*P^2*Q)+1/(32*P*Q^2))))*((n:ℝ)-1/(v-r)) := by ring
        _ ≤ (n:ℝ)*(G*W^2*W'*(1/(16*P^2*Q)+1/(32*P*Q^2)))*(n:ℝ) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := by unfold C; ring
    refine hB.trans ?_
    have h := mul_le_mul hWsq hW'le hW'.le (by norm_num : (0:ℝ)≤1)
    calc
      _ ≤ (1*(1/(n:ℝ)))*C := mul_le_mul_of_nonneg_right h hC
      _ = _ := by ring
  have h := noncommon_actual_product_bound ψ L n a b hn ha hb hab P Q G r (r+q) v hP hQ
    (by linarith) hcut hv hs hψ hψval
  dsimp only at h
  refine h.trans ?_
  rw [show r+q-r=q by ring]
  change (n:ℝ)*W^2/8*(2*A/(|N*((a:ℝ)-b)| *q)+2*A/(|N*((a:ℝ)+b)| *q))+
      (n:ℝ)*(G*W^2*W'*(1/(16*P^2*Q)+1/(32*P*Q^2))*(1/q-1/(v-r)))≤_
  exact (add_le_add hlead hrem).trans_eq (by dsimp [A,C]; ring)

#print axioms noncommon_actual_large_window_rate
end SineSharpLower
