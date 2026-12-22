/- SPDX-License-Identifier: MIT -/
import AdaptiveDWeighted
import Mathlib.Analysis.MeanInequalities
set_option warningAsError true
noncomputable section
open Finset
namespace SineSquareTail
open SineGeneralP Stein61 Stein61Rate Stein61Fourier Stein61Global

/-- Hölder converts the no-log pth moment to an adequate first moment.
The bound also applies to an empty finite set. -/
theorem finite_firstMoment_from_p {A : Type*} (S : Finset A) (f : A→ℝ)
    (p Q C : ℝ) (hp : 1<p) (hQ : 0<Q) (hcard : (S.card:ℝ)≤Q)
    (hC : 0≤C) (hf : ∀ a∈S,0≤f a)
    (hbound : (∑ a∈S,(f a)^p)≤C*Q^p) :
    (∑ a∈S,f a)≤C^(1/p)*Q^(2-1/p) := by
  have hp0 : 0<p := by linarith
  let r := p/(p-1)
  have hr : p.HolderConjugate r := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hrInv : 1/r=1-1/p := by
    unfold r
    field_simp [hp0.ne', (sub_ne_zero.mpr (ne_of_gt hp))]
  have hr0 : 0<1/r := by
    rw [hrInv]
    exact sub_pos.mpr ((div_lt_iff₀ hp0).2 (by simpa using hp))
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg S (f:=f) (g:=fun _ => (1:ℝ)) hr hf
    (fun _ _ => zero_le_one)
  simp only [mul_one,Real.one_rpow,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  have hpow : (∑ a∈S,(f a)^p)^(1/p)≤(C*Q^p)^(1/p) :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun a ha => Real.rpow_nonneg (hf a ha) _) hbound (by positivity)
  have hcardpow : (S.card:ℝ)^(1/r)≤Q^(1/r) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hcard hr0.le
  calc
    _ ≤ (∑ a∈S,(f a)^p)^(1/p)*(S.card:ℝ)^(1/r) := h
    _ ≤ (C*Q^p)^(1/p)*Q^(1/r) :=
      mul_le_mul hpow hcardpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (mul_nonneg hC (Real.rpow_nonneg hQ.le _)) _)
    _ = _ := by
      rw [Real.mul_rpow hC (Real.rpow_nonneg hQ.le _),← Real.rpow_mul hQ.le,
        show p*(1/p)=1 by field_simp,Real.rpow_one,hrInv,mul_assoc]
      have he : Q*Q^(1-1/p)=Q^(2-1/p) := by
        calc
          _ = Q^(1:ℝ)*Q^(1-1/p) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hQ]; congr 1; ring
      rw [he]

theorem adaptiveD_nonneg (q M a : ℕ) (b : ℕ→ℝ) (hb : ∀ m,0≤b m) :
    0≤adaptiveD q M a b := by
  unfold adaptiveD
  apply Finset.sum_nonneg
  intro m _
  apply mul_nonneg
  · split_ifs
    · norm_num
    · exact hb _
  · unfold adaptiveColumn
    split_ifs
    · norm_num
    · norm_num
    · exact inv_nonneg.mpr (circleGap_bounds _).1

def adaptiveMomentConst (p : ℝ) : ℝ :=
  (1+2/Real.pi)^p*(2*(∑' j : ℕ,(j:ℝ)^(-p)))

theorem adaptiveMomentConst_nonneg (p : ℝ) : 0≤adaptiveMomentConst p := by
  unfold adaptiveMomentConst
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (mul_nonneg (by norm_num)
    (tsum_nonneg fun j => Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem adaptiveD_actual_coeff_firstMoment (q M : ℕ) (hq : 0<q) (p : ℝ) (hp : 1<p) :
    (∑ a∈(range q).filter (fun a => Nat.Coprime q a),
      adaptiveD q M a (fun m => 4/Real.pi*sineWeight (m-1)))≤
      (adaptiveMomentConst p)^(1/p)*(q:ℝ)^(2-1/p) := by
  let S := (range q).filter (fun a => Nat.Coprime q a)
  let b := fun m : ℕ => 4/Real.pi*sineWeight (m-1)
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hq
  have hcard : (S.card:ℝ)≤(q:ℝ) := by exact_mod_cast
    (Finset.card_filter_le (range q) _).trans_eq (Finset.card_range q)
  have hn : ∀ a∈S,0≤adaptiveD q M a b := by
    intro a _
    apply adaptiveD_nonneg
    intro m
    exact mul_nonneg (by positivity) (sineWeight_nonneg _)
  have hbound := adaptiveD_actual_coeff_pMoment q M hq p hp
  have hb : (∑ a∈S,(adaptiveD q M a b)^p)≤adaptiveMomentConst p*(q:ℝ)^p := by
    unfold adaptiveMomentConst
    exact hbound.trans_eq (by ring)
  exact finite_firstMoment_from_p S (fun a => adaptiveD q M a b) p (q:ℝ)
    (adaptiveMomentConst p) hp hq0 hcard (adaptiveMomentConst_nonneg _) hn hb

#print axioms finite_firstMoment_from_p
#print axioms adaptiveD_actual_coeff_firstMoment
end SineSquareTail
