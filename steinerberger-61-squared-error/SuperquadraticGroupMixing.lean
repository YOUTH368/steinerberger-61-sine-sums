/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option warningAsError true
noncomputable section
open Finset
namespace SuperquadraticMixing

theorem rpow_difference_le {p x y B : ℝ} (hp : 1 ≤ p)
    (hx : x ∈ Set.Icc 0 B) (hy : y ∈ Set.Icc 0 B) :
    |x^p-y^p| ≤ p*B^(p-1)* |x-y| := by
  have hderiv (z : ℝ) : HasDerivAt (fun a : ℝ => a^p) (p*z^(p-1)) z :=
    Real.hasDerivAt_rpow_const (Or.inr hp)
  have hbound (z : ℝ) (hz : z ∈ Set.Icc 0 B) : ‖deriv (fun a : ℝ => a^p) z‖ ≤ p*B^(p-1) := by
    rw [(hderiv z).deriv,Real.norm_eq_abs,abs_of_nonneg (by positivity [hz.1])]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.1 hz.2 (sub_nonneg.mpr hp)) (by linarith)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := fun a : ℝ => a^p) (s := Set.Icc 0 B)
    (fun z _ => (hderiv z).differentiableAt) hbound (convex_Icc 0 B) hy hx
  simpa only [Real.norm_eq_abs] using h

theorem rpow_bound_mul {p S t : ℝ} (hp : 1 < p) (ht : 0≤t) (h : t≤S) :
    t^p ≤ S^(p-1)*t := by
  calc
    t^p = t^((p-1)+1) := by congr 1; ring
    _ = t^(p-1)*t := by rw [Real.rpow_add_of_nonneg ht (by linarith) (by norm_num), Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht h (by linarith)) ht

theorem group_mixing {ι : Type*} (I : Finset ι) (v x Y : ι→ℝ) (p : ℝ)
    (hp : 2<p) (hx : ∀ i∈I, |v i|≤x i) (hY : ∀ i∈I, 0≤Y i)
    (hlocal : ∀ i∈I, (x i)^(p-1)≤Y i)
    (htotal : (∑ i∈I,x i)^(p-1)≤∑ i∈I,Y i) :
    let S := ∑ i∈I,x i
    abs (|∑ i∈I,v i|^p-∑ i∈I,|v i|^p) ≤
      (4+(p+1)*2^(p-1)) * (∑ i∈I,Y i*(S-x i)) := by
  classical
  dsimp only
  let S := ∑ i∈I,x i
  have hx0 : ∀ i∈I, 0≤x i := fun i hi => (abs_nonneg _).trans (hx i hi)
  have hS : 0≤S := sum_nonneg hx0
  have hix (i : ι) (hi : i∈I) : x i≤S := single_le_sum hx0 hi
  have habsv (i : ι) (hi : i∈I) : |v i|≤S := (hx i hi).trans (hix i hi)
  have hgap (i : ι) (hi : i∈I) : 0≤S-x i := sub_nonneg.mpr (hix i hi)
  let B := ∑ i∈I,Y i*(S-x i)
  have hB : 0≤B := sum_nonneg fun i hi => mul_nonneg (hY i hi) (hgap i hi)
  have hp1 : 1<p := by linarith
  have hSp : S^p = S^(p-1)*S := by
    calc
      S^p = S^((p-1)+1) := by congr 1; ring
      _ = S^(p-1)*S := by rw [Real.rpow_add_of_nonneg hS (by linarith) (by norm_num),Real.rpow_one]
  have hsumabs (J : Finset ι) (hJI : J⊆I) : |∑ i∈J,v i|≤∑ i∈J,x i := by
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => hx i (hJI hi))
  have hpowrest (J : Finset ι) (hJI : J⊆I) :
      (∑ i∈J,|v i|^p) ≤ S^(p-1)*(∑ i∈J,x i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    exact (rpow_bound_mul hp1 (abs_nonneg _) (habsv i (hJI hi))).trans
      (mul_le_mul_of_nonneg_left (hx i (hJI hi)) (by positivity))
  have hsumPow : (∑ i∈I,|v i|^p)≤S^p := by
    rw [hSp]
    exact hpowrest I (Subset.rfl)
  have htotalPow : |∑ i∈I,v i|^p≤S^p :=
    Real.rpow_le_rpow (abs_nonneg _) (hsumabs I (Subset.rfl)) (by linarith)
  change abs (|∑ i∈I,v i|^p-∑ i∈I,|v i|^p) ≤ (4+(p+1)*2^(p-1))*B
  by_cases hsmall : ∀ i∈I,x i≤S/2
  · have hR : (S/2)*S^(p-1) ≤ B := by
      calc
        _ ≤ (S/2)*(∑ i∈I,Y i) := mul_le_mul_of_nonneg_left htotal (by positivity)
        _ = ∑ i∈I,Y i*(S/2) := by rw [mul_comm, sum_mul]
        _ ≤ _ := sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (by linarith [hsmall i hi]) (hY i hi)
    have hleft : abs (|∑ i∈I,v i|^p-∑ i∈I,|v i|^p)≤2*S^p := by
      rw [abs_le]
      constructor <;> linarith [Real.rpow_nonneg hS p, Real.rpow_nonneg (abs_nonneg (∑ i∈I,v i)) p,
          sum_nonneg (fun i (_ : i∈I) => Real.rpow_nonneg (abs_nonneg (v i)) p)]
    calc
      _ ≤ 2*S^p := hleft
      _ = 4*((S/2)*S^(p-1)) := by rw [hSp]; ring
      _ ≤ 4*B := mul_le_mul_of_nonneg_left hR (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        have h : 0≤(p+1)*2^(p-1) := by positivity
        linarith only [h]) hB
  · push Not at hsmall
    obtain ⟨j,hj,hjbig⟩ := hsmall
    let R := I.erase j
    have hRsub : R⊆I := erase_subset j I
    have hxR : (∑ i∈R,x i)=S-x j := by
      have h := sum_erase_add I x hj
      dsimp [R,S]
      linarith
    have hvR : (∑ i∈I,v i)=v j+(∑ i∈R,v i) := by
      rw [add_comm]
      exact (sum_erase_add I v hj).symm
    have hvRabs : |∑ i∈R,v i|≤S-x j := (hsumabs R hRsub).trans_eq hxR
    have hdist : abs (|∑ i∈I,v i|-|v j|)≤S-x j := by
      have h := abs_abs_sub_abs_le_abs_sub (∑ i∈I,v i) (v j)
      rw [hvR,show v j+(∑ i∈R,v i)-v j=(∑ i∈R,v i) by ring] at h
      rw [hvR]
      exact h.trans hvRabs
    have hdiff := rpow_difference_le hp1.le
      ⟨abs_nonneg _,hsumabs I (Subset.rfl)⟩ ⟨abs_nonneg _,habsv j hj⟩
    have hsumR : (∑ i∈I,|v i|^p)= |v j|^p+∑ i∈R,|v i|^p := by
      rw [add_comm]
      exact (sum_erase_add I (fun i=>|v i|^p) hj).symm
    have hrestPow : (∑ i∈R,|v i|^p)≤S^(p-1)*(S-x j) := by
      rw [←hxR]
      exact hpowrest R hRsub
    have hrestNonneg : 0≤∑ i∈R,|v i|^p := sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
    have hmain : abs (|∑ i∈I,v i|^p-∑ i∈I,|v i|^p)≤(p+1)*S^(p-1)*(S-x j) := by
      rw [hsumR,show |∑ i∈I,v i|^p-(|v j|^p+∑ i∈R,|v i|^p)=
        (|∑ i∈I,v i|^p-|v j|^p)+ -(∑ i∈R,|v i|^p) by ring]
      calc
        _ ≤ abs (|∑ i∈I,v i|^p-|v j|^p)+∑ i∈R,|v i|^p := by
          simpa only [abs_neg,abs_of_nonneg hrestNonneg] using
            abs_add_le (|∑ i∈I,v i|^p-|v j|^p) (-(∑ i∈R,|v i|^p))
        _ ≤ p*S^(p-1)*(S-x j)+S^(p-1)*(S-x j) :=
          add_le_add (hdiff.trans (mul_le_mul_of_nonneg_left hdist (by positivity))) hrestPow
        _ = _ := by ring
    have hpow : S^(p-1)≤(2:ℝ)^(p-1)*Y j := by
      calc
        _ ≤ (2*x j)^(p-1) := Real.rpow_le_rpow hS (by linarith) (by linarith)
        _ = (2:ℝ)^(p-1)*(x j)^(p-1) := Real.mul_rpow (by norm_num) (hx0 j hj)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hlocal j hj) (by positivity)
    have hterm : Y j*(S-x j)≤B := single_le_sum
      (fun i hi => mul_nonneg (hY i hi) (hgap i hi)) hj
    calc
      _ ≤ (p+1)*S^(p-1)*(S-x j) := hmain
      _ ≤ (p+1)*((2:ℝ)^(p-1)*Y j)*(S-x j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith)) (hgap j hj)
      _ = ((p+1)*2^(p-1))*(Y j*(S-x j)) := by ring
      _ ≤ ((p+1)*2^(p-1))*B := mul_le_mul_of_nonneg_left hterm (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        have h : 0≤(p+1)*2^(p-1) := by positivity
        linarith only [h]) hB

#print axioms group_mixing
end SuperquadraticMixing
