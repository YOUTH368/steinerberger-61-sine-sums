/- SPDX-License-Identifier: MIT -/
import AdaptiveOuterGap
import GeneralLpUniformEnvelope
import Mathlib.Analysis.MeanInequalitiesPow
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Finset Set
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

/-- Weighted Jensen with coefficient mass, applied to the finite actual
sine-prefix. No factor depending on the number of modes. -/
theorem centeredErrorPrefix_weighted_Jensen (n M : ℕ) (hM : 0<M)
    (x p : ℝ) (hp : 1<p) :
    |centeredErrorPrefix n M x|^p≤
      (2/Real.pi)^(p-1)*(4/Real.pi)*
      ∑ m∈range M,sineWeight m*|cosTailError n (((m:ℝ)+1)*x)|^p := by
  let w := fun m : ℕ => (4/Real.pi)*sineWeight m
  let f := fun m : ℕ => |cosTailError n (((m:ℝ)+1)*x)|
  let W := ∑ m∈range M,w m
  have hw (m : ℕ) : 0≤w m := mul_nonneg (by positivity) (sineWeight_nonneg m)
  have hW : 0<W := by
    have h0 : 0<w 0 := by unfold w sineWeight; positivity
    exact h0.trans_le (Finset.single_le_sum (fun m _ => hw m) (Finset.mem_range.mpr hM))
  have hWle : W≤2/Real.pi := by
    unfold W w
    rw [← Finset.mul_sum]
    have hs := summable_sineWeight.sum_le_tsum (range M) (fun m _ => sineWeight_nonneg m)
    rw [tsum_sineWeight_eq_half] at hs
    calc
      _ ≤ (4/Real.pi)*(1/2) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  let v := fun m => w m/W
  have hv (m : ℕ) : 0≤v m := div_nonneg (hw m) hW.le
  have hvsum : ∑ m∈range M,v m=1 := by
    unfold v
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ hW.ne'
  have hJ := Real.rpow_arith_mean_le_arith_mean_rpow (range M) v f
    (fun m _ => hv m) hvsum (fun m _ => abs_nonneg _) hp.le
  have hAbs : |centeredErrorPrefix n M x|≤∑ m∈range M,w m*f m := by
    unfold centeredErrorPrefix w f
    rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤4/Real.pi)]
    simp_rw [mul_assoc (4/Real.pi)]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs ..).trans_eq (by
        apply Finset.sum_congr rfl
        intro m _
        rw [abs_mul,abs_of_nonneg (sineWeight_nonneg _)])) (by positivity)
  have he : (∑ m∈range M,w m*f m)=W*∑ m∈range M,v m*f m := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    unfold v
    field_simp [hW.ne']
  have hs : 0≤∑ m∈range M,v m*f m := Finset.sum_nonneg fun m _ => mul_nonneg (hv m) (abs_nonneg _)
  calc
    _ ≤ (∑ m∈range M,w m*f m)^p := Real.rpow_le_rpow (abs_nonneg _) hAbs (by linarith)
    _ = W^p*(∑ m∈range M,v m*f m)^p := by rw [he,Real.mul_rpow hW.le hs]
    _ ≤ W^p*∑ m∈range M,v m*(f m)^p := mul_le_mul_of_nonneg_left hJ (Real.rpow_nonneg hW.le _)
    _ = W^(p-1)*∑ m∈range M,w m*(f m)^p := by
      unfold v
      have he' : (∑ m∈range M,w m/W*(f m)^p)= (∑ m∈range M,w m*(f m)^p)/W := by
        simp_rw [div_eq_mul_inv,show ∀ a b : ℝ,a*W⁻¹*b=a*b*W⁻¹ by intro a b;ring]
        rw [← Finset.sum_mul]
      rw [he',Real.rpow_sub hW,Real.rpow_one]
      ring
    _ ≤ _ := by
      have ht := Real.rpow_le_rpow hW.le hWle (by linarith : 0≤p-1)
      have hsum : 0≤∑ m∈range M,w m*(f m)^p :=
        Finset.sum_nonneg fun m _ => mul_nonneg (hw m) (Real.rpow_nonneg (abs_nonneg _) _)
      refine (mul_le_mul_of_nonneg_right ht hsum).trans_eq ?_
      unfold w f
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]

/-- Pointwise exterior estimate against any nonnegative scalar tail
majorant H which dominates the inverse pth power of the circle gap in the
permitted gap region. The integrated scalar bound is separate. -/
theorem adaptiveExterior_pointwise_Jensen (n M : ℕ) (hn : 0<n) (hM : 0<M)
    (x p : ℝ) (hp : 1<p)
    (hgap : ∀ m<M,1/(8*(M:ℝ))≤circleGap (((m:ℝ)+1)*x))
    (H : ℝ→ℝ) (hH : ∀ y,1/(8*(M:ℝ))≤circleGap y → (circleGap y)^(-p)≤H y) :
    |centeredErrorPrefix n M x|^p≤
      (2/Real.pi)^(p-1)*(4/Real.pi)*(n:ℝ)^(-p)*
      ∑ m∈range M,sineWeight m*H (((m:ℝ)+1)*x) := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  have hc : 0<1/(8*(M:ℝ)) := by positivity
  have hpoint (m : ℕ) (hm : m<M) :
      |cosTailError n (((m:ℝ)+1)*x)|^p≤(n:ℝ)^(-p)*H (((m:ℝ)+1)*x) := by
    let y := ((m:ℝ)+1)*x
    have hg : 0<circleGap y := hc.trans_le (hgap m hm)
    have hscalar := cosTailError_far_le_inv n hn y (circleGap y) hg le_rfl
    have hpow := Real.rpow_le_rpow (abs_nonneg _) hscalar (by linarith : 0≤p)
    refine hpow.trans ?_
    rw [div_eq_mul_inv,one_mul,← Real.rpow_neg_one,← Real.rpow_mul (mul_nonneg hg.le hn0.le),
      neg_one_mul,Real.mul_rpow hg.le hn0.le,mul_comm]
    exact mul_le_mul_of_nonneg_left (hH y (hgap m hm)) (Real.rpow_nonneg hn0.le _)
  refine (centeredErrorPrefix_weighted_Jensen n M hM x p hp).trans ?_
  have hsum : (∑ m∈range M,sineWeight m*|cosTailError n (((m:ℝ)+1)*x)|^p)≤
      ∑ m∈range M,sineWeight m*((n:ℝ)^(-p)*H (((m:ℝ)+1)*x)) :=
    Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hpoint m (Finset.mem_range.mp hm)) (sineWeight_nonneg _)
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  simp_rw [mul_left_comm (sineWeight _)]
  rw [← Finset.mul_sum]
  ring

#print axioms centeredErrorPrefix_weighted_Jensen
#print axioms adaptiveExterior_pointwise_Jensen
end SineSquareTail
