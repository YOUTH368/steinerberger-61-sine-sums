/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.MeanInequalitiesPow
set_option warningAsError true
noncomputable section
open Finset
namespace SineGeneralP

/-- A finite weighted nonnegative array whose columns have uniformly
bounded pth moment retains that bound times the pth power of total weight.
In particular, adding a constant-one dummy column is allowed. -/
theorem weighted_column_pMoment {A B : Type*} (S : Finset A) (T : Finset B)
    (w : B→ℝ) (f : A→B→ℝ) (p C : ℝ) (hp : 1≤p)
    (hw : ∀ i∈T,0≤w i) (hw0 : 0<∑ i∈T,w i)
    (hf : ∀ a∈S,∀ i∈T,0≤f a i)
    (hC : ∀ i∈T,(∑ a∈S,(f a i)^p)≤C) :
    (∑ a∈S,(∑ i∈T,w i*f a i)^p)≤(∑ i∈T,w i)^p*C := by
  let W := ∑ i∈T,w i
  have hW : 0<W := hw0
  let v := fun i => w i/W
  have hv : ∀ i∈T,0≤v i := fun i hi => div_nonneg (hw i hi) hW.le
  have hvsum : ∑ i∈T,v i=1 := by
    unfold v
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ hW.ne'
  have hpoint (a : A) (ha : a∈S) :
      (∑ i∈T,w i*f a i)^p≤W^p*∑ i∈T,v i*(f a i)^p := by
    have h := Real.rpow_arith_mean_le_arith_mean_rpow T v (f a) hv hvsum (hf a ha) hp
    have he : (∑ i∈T,w i*f a i)=W*(∑ i∈T,v i*f a i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold v
      field_simp [hW.ne']
    rw [he,Real.mul_rpow hW.le (Finset.sum_nonneg fun i hi => mul_nonneg (hv i hi) (hf a ha i hi))]
    exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hW.le _)
  calc
    _ ≤ ∑ a∈S,W^p*∑ i∈T,v i*(f a i)^p := Finset.sum_le_sum hpoint
    _ = W^p*(∑ i∈T,v i*∑ a∈S,(f a i)^p) := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
    _ ≤ W^p*(∑ i∈T,v i*C) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hW.le _)
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hC i hi) (hv i hi)
    _ = _ := by rw [← Finset.sum_mul,hvsum,one_mul]

#print axioms weighted_column_pMoment
end SineGeneralP
