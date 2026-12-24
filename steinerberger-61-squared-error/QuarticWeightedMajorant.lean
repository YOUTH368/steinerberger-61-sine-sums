/- SPDX-License-Identifier: MIT -/
import QuarticTupleGlobalBound
import QuarticTupleSummability
import SharpSuperquadFourierSummability
import SharpPairGlobal
set_option warningAsError true
noncomputable section
open Filter Finset
open scoped Topology BigOperators
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

def quartetIndex (z : Fin 4→ℕ) : Fin 4→ℕ := fun i=>z i+1

def quartetCoeff (z : Fin 4→ℕ) : ℝ := ∏ i,coeff (z i)

def quartetWeightedMajorant (z : Fin 4→ℕ) : ℝ :=
  quartetCoeff z*quartetGlobalMajorant (quartetIndex z)

theorem quartetCoeff_nonneg (z : Fin 4→ℕ) : 0≤quartetCoeff z :=
  Finset.prod_nonneg (fun i _=>sharp_coeff_nonneg (z i))

theorem coeff_shift_weight (m : ℕ) : coeff m=sharpFourierWeight (m+1) := by
  rw [sharpFourierWeight_shift]
  unfold coeff sineWeight
  rw [mul_one_div,div_div]

theorem coeff_power_log_summable (β : ℝ) (hβ : β<1) :
    Summable (fun m : ℕ=>coeff m*((m:ℝ)+1)^β*(1+Real.log ((m:ℝ)+1))) := by
  have h := (summable_nat_add_iff 1).2 (sharpSuperWeight_summable_power_log β hβ)
  simpa only [←coeff_shift_weight,Nat.cast_add,Nat.cast_one] using h

theorem coeff_power_log_nonneg (β : ℝ) (m : ℕ) :
    0≤coeff m*((m:ℝ)+1)^β*(1+Real.log ((m:ℝ)+1)) := by
  have h₁ := sharp_coeff_nonneg m
  have h₂ := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) m] : 1≤(m:ℝ)+1)
  positivity

theorem coeff_half_summable :
    Summable (fun m : ℕ=>coeff m*((m:ℝ)+1)^(1/2:ℝ)) := by
  apply (coeff_power_log_summable (1/2) (by norm_num)).of_nonneg_of_le
    (fun m=>mul_nonneg (sharp_coeff_nonneg m) (by positivity))
  intro m
  have h := Real.log_nonneg (show 1≤(m:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) m])
  exact le_mul_of_one_le_right (mul_nonneg (sharp_coeff_nonneg m) (by positivity)) (by linarith)

theorem quartet_weighted_one_summable (g : ℕ→ℝ) (hg : ∀m,0≤g m)
    (hs : Summable (fun m=>coeff m*g m)) (i : Fin 4) :
    Summable (fun z : Fin 4→ℕ=>quartetCoeff z*g (z i)) := by
  let w (j : Fin 4) (m : ℕ) : ℝ := coeff m*(if j=i then g m else 1)
  have hw (j : Fin 4) : Summable (w j) := by
    unfold w
    by_cases h : j=i
    · simpa [h] using hs
    · simpa [h] using coeff_hasSum.summable
  have h0 (j : Fin 4) (m : ℕ) : 0≤w j m := by
    unfold w
    split
    · exact mul_nonneg (sharp_coeff_nonneg _) (hg _)
    · exact mul_nonneg (sharp_coeff_nonneg _) zero_le_one
  apply (QuarticTupleSupport.quartic_tuple_product_summable w hw h0).congr
  intro z
  unfold w quartetCoeff
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j hj hji; simp [hji]
  · simp

theorem quartet_weighted_log_summable (i : Fin 4) :
    Summable (fun z : Fin 4→ℕ=>quartetCoeff z*(1+Real.log ((z i:ℝ)+1))) := by
  apply quartet_weighted_one_summable (fun m : ℕ=>1+Real.log ((m:ℝ)+1)) _ _ i
  · intro m
    linarith [Real.log_nonneg (show 1≤(m:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) m])]
  · simpa only [Real.rpow_zero,mul_one] using coeff_power_log_summable 0 (by norm_num)

theorem quartet_weighted_power_log_summable (β : ℝ) (hβ : β<1) (i : Fin 4) :
    Summable (fun z : Fin 4→ℕ=>quartetCoeff z*(((z i:ℝ)+1)^β*(1+Real.log ((z i:ℝ)+1)))) := by
  apply quartet_weighted_one_summable (fun m : ℕ=>((m:ℝ)+1)^β*(1+Real.log ((m:ℝ)+1))) _ _ i
  · intro m
    have h := Real.log_nonneg (show 1≤(m:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) m])
    positivity
  · simpa only [mul_assoc] using coeff_power_log_summable β hβ

theorem quartet_weighted_pair_summable (i j : Fin 4) :
    Summable (fun z : Fin 4→ℕ=>quartetCoeff z*(2*(1+Real.log ((z i:ℝ)+1))+
      4*((z j:ℝ)+1)^(1-1/3:ℝ)*(1+Real.log ((z j:ℝ)+1)))) := by
  have h := ((quartet_weighted_log_summable i).mul_left 2).add
    ((quartet_weighted_power_log_summable (1-1/3) (by norm_num) j).mul_left 4)
  apply h.congr
  intro z
  ring

theorem quartet_weighted_pairMajorant_summable :
    Summable (fun z : Fin 4→ℕ=>quartetCoeff z*quartetPairMajorant (quartetIndex z)) := by
  have h := (summable_sum (s:=(Finset.univ : Finset (Fin 4))) (fun i _=>
    summable_sum (s:=(Finset.univ : Finset (Fin 4))) (fun j _=>quartet_weighted_pair_summable i j))).mul_left
      (scalarTailMassConst 3)
  apply h.congr
  intro z
  unfold quartetPairMajorant quartetIndex
  simp only [Nat.cast_add,Nat.cast_one]
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  ring

theorem quartet_weighted_half_product_summable :
    Summable (fun z : Fin 4→ℕ=>quartetCoeff z*((z 0:ℝ)+1)^(1/2:ℝ)*((z 1:ℝ)+1)^(1/2:ℝ)) := by
  let w (i : Fin 4) (m : ℕ) := coeff m*(if i=0 ∨ i=1 then ((m:ℝ)+1)^(1/2:ℝ) else 1)
  have hw (i : Fin 4) : Summable (w i) := by
    unfold w
    by_cases h : i=0 ∨ i=1
    · simpa [h] using coeff_half_summable
    · simpa [h] using coeff_hasSum.summable
  have h0 (i : Fin 4) (m : ℕ) : 0≤w i m := by
    unfold w
    split
    · exact mul_nonneg (sharp_coeff_nonneg _) (by positivity)
    · exact mul_nonneg (sharp_coeff_nonneg _) zero_le_one
  apply (QuarticTupleSupport.quartic_tuple_product_summable w hw h0).congr
  intro z
  unfold w quartetCoeff
  rw [Fin.prod_univ_four,Fin.prod_univ_four]
  simp only [show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,or_self,if_false,if_true,true_or,or_true,eq_self,mul_one]
  ring

theorem min_le_half_product (x y : ℝ) (hx : 0<x) (hy : 0<y) :
    min x y ≤ x^(1/2:ℝ)*y^(1/2:ℝ) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h]
    have hh := Real.rpow_le_rpow hx.le h (by norm_num : 0≤(1/2:ℝ))
    calc
      x=x^(1/2:ℝ)*x^(1/2:ℝ) := by rw [←Real.rpow_add hx,show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]
      _≤_ := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hx.le _)
  · rw [min_eq_right h]
    have hh := Real.rpow_le_rpow hy.le h (by norm_num : 0≤(1/2:ℝ))
    calc
      y=y^(1/2:ℝ)*y^(1/2:ℝ) := by rw [←Real.rpow_add hy,show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]
      _≤_ := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hy.le _)

theorem quartet_weighted_min_summable :
    Summable (fun z : Fin 4→ℕ=>quartetCoeff z*(min ((z 0:ℝ)+1) ((z 1:ℝ)+1))) := by
  apply quartet_weighted_half_product_summable.of_nonneg_of_le
  · intro z
    exact mul_nonneg (quartetCoeff_nonneg _) (le_min (by positivity) (by positivity))
  · intro z
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (min_le_half_product _ _ (by positivity) (by positivity)) (quartetCoeff_nonneg _)

theorem quartetLocalConst_nonneg : 0≤quartetLocalConst := by
  unfold quartetLocalConst sharpProfileConst
  have h := sharpGroupMidpointConst_ge_two
  have hD := logSinRateConst_nonneg
  positivity

theorem quartetPairMajorant_nonneg (a : Fin 4→ℕ) (ha : ∀i,0<a i) : 0≤quartetPairMajorant a := by
  unfold quartetPairMajorant
  have hC : 0≤scalarTailMassConst 3 := by
    unfold scalarTailMassConst
    have hD := logSinRateConst_nonneg
    positivity
  apply mul_nonneg hC
  apply sum_nonneg
  intro i hi
  apply sum_nonneg
  intro j hj
  have h1 := Real.log_nonneg (show 1≤(a i:ℝ) by exact_mod_cast ha i)
  have h2 := Real.log_nonneg (show 1≤(a j:ℝ) by exact_mod_cast ha j)
  positivity

theorem quartetWeightedMajorant_nonneg (z : Fin 4→ℕ) : 0≤quartetWeightedMajorant z := by
  unfold quartetWeightedMajorant quartetGlobalMajorant
  exact mul_nonneg (quartetCoeff_nonneg _) (add_nonneg (quartetPairMajorant_nonneg _ (fun i=>Nat.succ_pos _))
    (mul_nonneg quartetLocalConst_nonneg (by positivity)))

theorem quartetWeightedMajorant_summable : Summable quartetWeightedMajorant := by
  have h := quartet_weighted_pairMajorant_summable.add (quartet_weighted_min_summable.mul_left quartetLocalConst)
  apply h.congr
  intro z
  unfold quartetWeightedMajorant quartetGlobalMajorant quartetIndex
  simp only [Nat.cast_add,Nat.cast_one]
  ring

theorem quartetWeightedTail_tendsto_zero :
    Tendsto (fun M : ℕ=>∑' z : Fin 4→ℕ,if ∀i,z i<M then 0 else quartetWeightedMajorant z) atTop (𝓝 0) :=
  QuarticTupleSupport.quartic_tuple_tail_tendsto quartetWeightedMajorant quartetWeightedMajorant_summable
    quartetWeightedMajorant_nonneg

#print axioms quartetWeightedMajorant_summable
#print axioms quartetWeightedTail_tendsto_zero
end SineSquareTail
