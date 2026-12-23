/- SPDX-License-Identifier: MIT -/
import SharpScalarAbelBridge
import Mathlib.Analysis.Real.Pi.Bounds
set_option warningAsError true
noncomputable section
open Finset
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail

theorem positive_half_sin_bounds {x : ℝ} (hx : 0<x) (hx2 : x≤1/2) :
    2*x≤Real.sin (Real.pi*x) ∧ Real.sin (Real.pi*x)≤(315/100)*x := by
  have hlow := Real.mul_le_sin (show 0≤Real.pi*x by positivity)
    (show Real.pi*x≤Real.pi/2 by nlinarith [Real.pi_pos])
  have hpi : (2/Real.pi)*(Real.pi*x)=2*x := by
    field_simp [Real.pi_ne_zero]
  rw [hpi] at hlow
  exact ⟨hlow,(Real.sin_le (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) hx.le)⟩

theorem first_frequency_good_lower (n : ℕ) (x : ℝ)
    (hx : 0<x) (hx2 : x≤1/2)
    (hsmall : abelW (n+1) ≤ x/10) (hgood : (9/10:ℝ)≤|abelU n x|) :
    (13/100)*abelW n/x≤|cosTailError n x| := by
  let s := Real.sin (Real.pi*x)
  let w := abelW n
  let e := cosTailError n x
  have hwb : 0<w := abelW_pos _
  have hs := positive_half_sin_bounds hx hx2
  have hs0 : 0<s := by change 0<Real.sin _; linarith [hs.1]
  have hrem := scalar_abel_actual n x hx hx2
  change |2*s*e-w*abelU n x|≤w*abelW (n+1)/s at hrem
  have hw' : abelW (n+1)/s≤1/20 := by
    apply (div_le_iff₀ hs0).2
    change abelW (n+1)≤1/20*Real.sin (Real.pi*x)
    linarith [hs.1,hsmall]
  have hrem' : |2*s*e-w*abelU n x|≤w/20 := by
    calc
      _ ≤ w*abelW (n+1)/s := hrem
      _ = w*(abelW (n+1)/s) := by ring
      _ ≤ w*(1/20) := mul_le_mul_of_nonneg_left hw' hwb.le
      _ = w/20 := by ring
  have htri : w*|abelU n x|≤2*s*|e|+w/20 := by
    have heq : w*abelU n x=(2*s*e)-(2*s*e-w*abelU n x) := by ring
    have hh := abs_sub (2*s*e) (2*s*e-w*abelU n x)
    rw [← heq,abs_mul,abs_of_pos hwb,abs_mul,abs_of_nonneg (show 0≤2*s by positivity)] at hh
    exact hh.trans (add_le_add le_rfl hrem')
  have hin : (85/100)*w≤2*s*|e| := by
    have hg := mul_le_mul_of_nonneg_left hgood hwb.le
    nlinarith only [hg,htri]
  have h6 : 2*s*|e|≤(63/10)*x*|e| := by
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    change 2*Real.sin (Real.pi*x)≤63/10*x
    linarith [hs.2]
  apply (div_le_iff₀ hx).2
  have hfin := hin.trans h6
  nlinarith only [hfin,hwb.le]

theorem actual_tail_far_half (n : ℕ) (t : ℝ) (ht : 0<t) (ht2 : t≤1/2) :
    |cosTailError n t|≤abelW n/(2*t) := by
  have hs : 0≤Real.sin (Real.pi*t) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by positivity) (by nlinarith [Real.pi_pos])
  have h := cosHarmonic_logSin_far n t ht ht2
  unfold cosTailError
  rw [abs_of_nonneg hs]
  simpa [abelW, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h

/-- A group of signed modes assigned to the zero rational point, with a
dominant first coefficient and the exact positive half-cell upper envelopes.
This finite pointwise inequality is a lower-bound ingredient only. -/
theorem zero_group_dominance (n : ℕ) (x : ℝ) (I : Finset ℕ)
    (h0 : 0∈I) (hx : 0<x) (hx2 : x≤1/2)
    (hsmall : abelW (n+1)≤x/10) (hgood : (9/10:ℝ)≤|abelU n x|)
    (hcell : ∀ i∈I, ((i:ℝ)+1)*x≤1/2)
    (a : ℕ→ℝ) (ha : ∀ i∈I,0≤a i)
    (hrest : ∑ i∈I.erase 0,a i≤a 0/2) :
    (1/200)*a 0*abelW n/x ≤ |∑ i∈I,a i*cosTailError n (((i:ℝ)+1)*x)| := by
  classical
  let w := abelW n
  let e := cosTailError n x
  let R := ∑ i∈I.erase 0,a i*cosTailError n (((i:ℝ)+1)*x)
  have hw : 0<w := abelW_pos _
  have hR : |R|≤a 0*w/(8*x) := by
    calc
      _ ≤ ∑ i∈I.erase 0,|a i*cosTailError n (((i:ℝ)+1)*x)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i∈I.erase 0,a i*(w/(4*x)) := by
        apply sum_le_sum
        intro i hi
        have hiI := mem_of_mem_erase hi
        have hiNE : i ≠ 0 := ne_of_mem_erase hi
        have hi0 : (1 : ℕ) ≤ i := by omega
        have hit : 0<((i:ℝ)+1)*x := by positivity
        have h := actual_tail_far_half n _ hit (hcell i hiI)
        rw [abs_mul,abs_of_nonneg (ha i hiI)]
        apply mul_le_mul_of_nonneg_left _ (ha i hiI)
        refine h.trans ?_
        apply div_le_div_of_nonneg_left hw.le (by positivity)
        have hcast : (1:ℝ) ≤ (i:ℝ) := by exact_mod_cast hi0
        nlinarith only [mul_nonneg (sub_nonneg.mpr hcast) hx.le]
      _ = (∑ i∈I.erase 0,a i)*(w/(4*x)) := by rw [sum_mul]
      _ ≤ a 0/2*(w/(4*x)) := mul_le_mul_of_nonneg_right hrest (by positivity)
      _ = _ := by ring
  have hsum : (∑ i∈I,a i*cosTailError n (((i:ℝ)+1)*x))=a 0*e+R := by
    rw [←sum_erase_add I (fun i=>a i*cosTailError n (((i:ℝ)+1)*x)) h0]
    dsimp [e,R]
    simp only [Nat.cast_zero,zero_add,one_mul]
    ring
  rw [hsum]
  have hmain : a 0*((13/100)*w/x)≤|a 0*e| := by
    rw [abs_mul,abs_of_nonneg (ha 0 h0)]
    exact mul_le_mul_of_nonneg_left (first_frequency_good_lower n x hx hx2 hsmall hgood) (ha 0 h0)
  have htri : |a 0*e|≤|a 0*e+R|+|R| := by
    have h := abs_sub (a 0*e+R) R
    rwa [add_sub_cancel_right] at h
  have h := hmain.trans (htri.trans (add_le_add le_rfl hR))
  have hh : a 0*((13/100)*w/x)-a 0*w/(8*x)=(1/200)*a 0*w/x := by ring
  linarith only [h,hh]

#print axioms zero_group_dominance
end SineSharpLower
