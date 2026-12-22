/- SPDX-License-Identifier: MIT -/
import AdaptiveResidueActual
import AdaptiveWeightedMoment
set_option warningAsError true
noncomputable section
open Finset
namespace SineSquareTail
open SineGeneralP Stein61 Stein61Rate Stein61Fourier Stein61Global

def adaptiveColumn (q a m : ℕ) : ℝ :=
  if m=0 then 1 else if q∣m then 0 else
    (circleGap (((m:ℝ)*(a:ℝ))/(q:ℝ)))⁻¹

def adaptiveD (q M a : ℕ) (b : ℕ→ℝ) : ℝ :=
  ∑ m∈range (M+1), (if m=0 then 1 else b m)*adaptiveColumn q a m

/-- With a constant-one dummy column, the denominator error D has pth
moment O(q^p), with the full total coefficient mass and zeta constant
explicit. All nonresonant columns are actual circle-gap inverse values. -/
theorem adaptiveD_pMoment_uniform (q M : ℕ) (hq : 0<q) (p : ℝ) (hp : 1<p)
    (b : ℕ→ℝ) (hb : ∀ m,0≤b m) :
    (∑ a∈(range q).filter (fun a => Nat.Coprime q a), (adaptiveD q M a b)^p) ≤
      (∑ m∈range (M+1), (if m=0 then 1 else b m))^p *
      (2*(q:ℝ)^p * (∑' j : ℕ, (j:ℝ)^(-p))) := by
  classical
  let S := (range q).filter (fun a => Nat.Coprime q a)
  let T := range (M+1)
  let w := fun m : ℕ => if m=0 then (1:ℝ) else b m
  let f := fun a m => adaptiveColumn q a m
  have hw : ∀ m∈T,0≤w m := by intro m _; unfold w; split_ifs; norm_num; exact hb m
  have hw0 : 0<∑ m∈T,w m := by
    have hmem : 0∈T := Finset.mem_range.mpr (by omega)
    have h := Finset.single_le_sum hw hmem
    have h0 : w 0=1 := by simp [w]
    rw [h0] at h
    linarith
  have hf : ∀ a∈S,∀ i∈T,0≤f a i := by
    intro a _ m _
    unfold f adaptiveColumn
    split_ifs
    · norm_num
    · norm_num
    · exact inv_nonneg.mpr (circleGap_bounds _).1
  let Z := ∑' j : ℕ, (j:ℝ)^(-p)
  have hsum : Summable (fun j : ℕ => (j:ℝ)^(-p)) :=
    (Real.summable_nat_rpow (p := -p)).mpr (by linarith)
  have hZ : 1≤Z := by
    have h := hsum.sum_le_tsum {1} (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    simpa [Z] using h
  have hZ0 : 0≤Z := by linarith
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hqpow : (q:ℝ)≤(q:ℝ)^p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq1 hp.le
  have hC0 : 0≤2*(q:ℝ)^p*Z := by positivity
  have hC : ∀ i∈T,(∑ a∈S,(f a i)^p)≤2*(q:ℝ)^p*Z := by
    intro m _
    by_cases hm0 : m=0
    · have hcount : (S.card:ℝ)≤(q:ℝ) := by exact_mod_cast
        (Finset.card_filter_le (range q) _).trans_eq (Finset.card_range q)
      simp only [f,adaptiveColumn,hm0,if_pos,Real.one_rpow,Finset.sum_const,nsmul_eq_mul,mul_one]
      calc
        _ ≤ (q:ℝ) := hcount
        _ ≤ (q:ℝ)^p := hqpow
        _ ≤ _ := by nlinarith [mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) p) (sub_nonneg.mpr hZ)]
    · by_cases hdiv : q∣m
      · simp only [f,adaptiveColumn,if_neg hm0,if_pos hdiv,Real.zero_rpow (by linarith : p≠0),Finset.sum_const_zero]
        exact hC0
      · simp only [f,adaptiveColumn,if_neg hm0,if_neg hdiv]
        exact coprime_frequency_pMoment_uniform q m hq hdiv p hp
  exact weighted_column_pMoment S T w f p (2*(q:ℝ)^p*Z) hp.le hw hw0 hf hC

/-- Actual centered sine-series coefficient b_m=4/(π(4m²−1)) for m≥1. -/
theorem adaptiveD_actual_coeff_pMoment (q M : ℕ) (hq : 0<q) (p : ℝ) (hp : 1<p) :
    (∑ a∈(range q).filter (fun a => Nat.Coprime q a),
      (adaptiveD q M a (fun m => 4/Real.pi*sineWeight (m-1)))^p) ≤
      (1+2/Real.pi)^p*(2*(q:ℝ)^p*(∑' j : ℕ,(j:ℝ)^(-p))) := by
  let b := fun m : ℕ => 4/Real.pi*sineWeight (m-1)
  have hb : ∀ m,0≤b m := fun m =>
    mul_nonneg (by positivity) (sineWeight_nonneg _)
  have hW : (∑ m∈range (M+1), (if m=0 then 1 else b m))≤1+2/Real.pi := by
    rw [Finset.sum_range_succ']
    have hsum : (∑ m∈range M, (if m+1=0 then 1 else b (m+1)))=
        (4/Real.pi)*(∑ m∈range M,sineWeight m) := by
      simp only [Nat.add_one_ne_zero,if_false,b,Nat.add_sub_cancel,Finset.mul_sum]
    rw [if_pos rfl,hsum]
    have h := summable_sineWeight.sum_le_tsum (range M) (fun m _ => sineWeight_nonneg m)
    rw [tsum_sineWeight_eq_half] at h
    have h' := mul_le_mul_of_nonneg_left h (show 0≤4/Real.pi by positivity)
    calc
      _ ≤ (4/Real.pi)*(1/2)+1 := add_le_add h' le_rfl
      _ = _ := by ring
  have hW0 : 0≤∑ m∈range (M+1),(if m=0 then (1:ℝ) else b m) := by
    apply Finset.sum_nonneg
    intro m _
    split_ifs
    · norm_num
    · exact hb _
  exact (adaptiveD_pMoment_uniform q M hq p hp b hb).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hW0 hW (by linarith))
      (mul_nonneg (by positivity) (tsum_nonneg fun j => Real.rpow_nonneg (Nat.cast_nonneg _) _)))

#print axioms adaptiveD_actual_coeff_pMoment
#print axioms adaptiveD_pMoment_uniform
end SineSquareTail
