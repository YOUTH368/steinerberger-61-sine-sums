/- SPDX-License-Identifier: MIT -/
import SharpRationalConditionalBounds
import QuarticTupleMixingBound
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

def quartetLift (n a : ℕ) (y : ℝ) : ℝ :=
  if |(a:ℝ)*y|≤(n:ℝ)/2 then cosTailError n ((a:ℝ)*y/(n:ℝ)) else 0

def quartetProfile (a : ℕ) (y : ℝ) : ℝ := cosTailErrorProfile ((a:ℝ)*y)

theorem quartet_scalar_bounds (n a : ℕ) (hn : 2≤n) (ha : 0<a)
    (hmid : ∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 → |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤sharpGroupMidpointConst/(n:ℝ))
    (y : ℝ) (hy : y≠0) :
    |quartetLift n a y-quartetProfile a y|≤sharpGroupMidpointConst/(n:ℝ) ∧
    |quartetLift n a y|≤sharpGroupEnvelope 4 y ∧ |quartetProfile a y|≤sharpGroupEnvelope 4 y := by
  have h := sharpRationalActual_profile_bounds n hn hmid {a} (fun _=>1) 1 (by norm_num)
    (by simpa using ha) (fun _ _=>zero_le_one) 4 y (by norm_num) hy
  simpa [sharpRationalMass, sharpRationalModes, sharpRationalLift, sharpRationalLimit,
    SharpGrouping.groupedFiniteTail, SharpGrouping.groupedFiniteLimit,quartetLift,quartetProfile,
    sharpGroupEnvelope_abs] using h

/-- Explicit quartic multilinear telescoping inequality (no dependence on
individual frequencies or interpolation parameter). -/
theorem four_product_difference_bound (u v : Fin 4→ℝ) (J D : ℝ) (hJ : 0≤J) (hD : 0≤D)
    (hu : ∀i,|u i|≤J) (hv : ∀i,|v i|≤J) (hd : ∀i,|u i-v i|≤D) :
    |(∏ i,u i)-(∏ i,v i)|≤4*D*J^3 := by
  rw [Fin.prod_univ_four,Fin.prod_univ_four]
  rw [show u 0*u 1*u 2*u 3-v 0*v 1*v 2*v 3 =
    (u 0-v 0)*u 1*u 2*u 3+v 0*(u 1-v 1)*u 2*u 3+v 0*v 1*(u 2-v 2)*u 3+v 0*v 1*v 2*(u 3-v 3) by ring]
  calc
    _≤|(u 0-v 0)*u 1*u 2*u 3|+|v 0*(u 1-v 1)*u 2*u 3|+
      |v 0*v 1*(u 2-v 2)*u 3|+|v 0*v 1*v 2*(u 3-v 3)| :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _≤D*J*J*J+J*D*J*J+J*J*D*J+J*J*J*D := by
      simp only [abs_mul]
      gcongr
      all_goals first | exact hd _ | exact hu _ | exact hv _
    _=_ := by ring

theorem four_product_abs_le (u : Fin 4→ℝ) (J : ℝ) (hu : ∀i,|u i|≤J) :
    |∏ i,u i|≤J^4 := by
  rw [Finset.abs_prod]
  calc
    _≤∏ _i : Fin 4,J := Finset.prod_le_prod (fun i _=>abs_nonneg (u i)) (fun i _=>hu i)
    _=_ := by rw [Finset.prod_const]; congr

def quartetLocalTestError (n : ℕ) (a : Fin 4→ℕ) (r : ℝ) (ψ : ℝ→ℝ) (y : ℝ) : ℝ :=
  ψ (r+y/(n:ℝ))*(∏ i,quartetLift n (a i) y)-ψ r*(∏ i,quartetProfile (a i) y)

/-- Uniform pointwise local quartet discrepancy, expressed in exactly the
critical-envelope terms already known integrable at rate 1/n for p=4. -/
theorem quartetLocalTestError_bound (n : ℕ) (a : Fin 4→ℕ) (hn : 2≤n) (ha : ∀i,0<a i)
    (hmid : ∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 → |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤sharpGroupMidpointConst/(n:ℝ))
    (ψ : ℝ→ℝ) (hb : ∀x,|ψ x|≤1) (hl : ∀x z,|ψ x-ψ z|≤|x-z|) (r y : ℝ) (hy : y≠0) :
    |quartetLocalTestError n a r ψ y|≤
      (4*sharpGroupMidpointConst+2)*min ((sharpGroupEnvelope 4 y)^3/(n:ℝ)) ((sharpGroupEnvelope 4 y)^4)
        +2*min 1 (|y|/(n:ℝ))*(sharpGroupEnvelope 4 y)^4 := by
  let J := sharpGroupEnvelope 4 y
  let C := sharpGroupMidpointConst
  let u i := quartetLift n (a i) y
  let v i := quartetProfile (a i) y
  have hJ : 0≤J := sharpGroupEnvelope_nonneg 4 y (by norm_num)
  have hC : 2≤C := sharpGroupMidpointConst_ge_two
  have hn0 : 0<(n:ℝ) := by positivity
  have hu (i : Fin 4) : |u i|≤J := (quartet_scalar_bounds n (a i) hn (ha i) hmid y hy).2.1
  have hv (i : Fin 4) : |v i|≤J := (quartet_scalar_bounds n (a i) hn (ha i) hmid y hy).2.2
  have hd (i : Fin 4) : |u i-v i|≤C/(n:ℝ) := (quartet_scalar_bounds n (a i) hn (ha i) hmid y hy).1
  have huP := four_product_abs_le u J hu
  have hvP := four_product_abs_le v J hv
  have hdiff : |(∏ i,u i)-(∏ i,v i)|≤
      (4*C+2)*min (J^3/(n:ℝ)) (J^4) := by
    rw [mul_min_of_nonneg _ _ (by linarith : 0≤4*C+2)]
    apply le_min
    · exact (four_product_difference_bound u v J (C/n) hJ (by positivity) hu hv hd).trans
        (by rw [show 4*(C/(n:ℝ))*J^3=4*C*(J^3/(n:ℝ)) by ring]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · have h : |(∏ i,u i)-(∏ i,v i)|≤|(∏ i,u i)|+|(∏ i,v i)| := by rw [sub_eq_add_neg]; simpa only [abs_neg] using abs_add_le (∏ i,u i) (-(∏ i,v i))
      refine (h.trans (add_le_add huP hvP)).trans ?_
      rw [←two_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hψ : |ψ (r+y/(n:ℝ))-ψ r|≤2*min 1 (|y|/(n:ℝ)) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]
    apply le_min
    · have h : |ψ (r+y/(n:ℝ))-ψ r|≤|ψ (r+y/(n:ℝ))|+|ψ r| := by rw [sub_eq_add_neg]; simpa only [abs_neg] using abs_add_le (ψ (r+y/(n:ℝ))) (-ψ r)
      linarith [hb (r+y/(n:ℝ)),hb r]
    · have h := hl (r+y/(n:ℝ)) r
      rw [show r+y/(n:ℝ)-r=y/(n:ℝ) by ring,abs_div,abs_of_pos hn0] at h
      linarith [div_nonneg (abs_nonneg y) hn0.le]
  change |ψ (r+y/(n:ℝ))*(∏ i,u i)-ψ r*(∏ i,v i)|≤_
  rw [show ψ (r+y/(n:ℝ))*(∏ i,u i)-ψ r*(∏ i,v i)=
    ψ (r+y/(n:ℝ))*((∏ i,u i)-(∏ i,v i))+(ψ (r+y/(n:ℝ))-ψ r)*(∏ i,v i) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)).trans (by simpa [C,J] using hdiff))
    (mul_le_mul hψ hvP (abs_nonneg _) (by positivity))

#print axioms quartet_scalar_bounds
#print axioms four_product_difference_bound
#print axioms quartetLocalTestError_bound
end SineSquareTail
