/- SPDX-License-Identifier: MIT -/
import SharpOffdiagLocalACJoined
import SharpDiagonalLimitFullJoined
import SharpPairTestsFullJoined
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
namespace SineSharpLower

/-- The oscillatory product of two distinct modes has only nonzero
frequencies. On a positive window near their common root zero, a Lipschitz
test vanishing at zero cancels one order of the double pole. The bound is
uniform in the Lipschitz test. -/
theorem common_lead_product_bound (ψ : ℝ→ℝ) (L : NNReal)
    (n a b : ℕ) (ha : 0<a) (hb : 0<b) (hab : a≠b)
    (u v : ℝ) (hu : 0<u) (huv : u≤v)
    (hva : (a:ℝ)*v≤1/2) (hvb : (b:ℝ)*v≤1/2)
    (hψ : LipschitzWith L ψ) (hroot : ψ 0=0) :
    |(n:ℝ)*(∫ x in u..v, ψ x*scalarLead n ((a:ℝ)*x)*scalarLead n ((b:ℝ)*x))| ≤
      (n:ℝ)*abelW n^2/8*
       (2*((L:ℝ)*(1/(4*(a:ℝ)*b)+Real.pi/(4*(a:ℝ)*b)))/
         (|(2*(n:ℝ)+1)*Real.pi*((a:ℝ)-b)| *u)+
        2*((L:ℝ)*(1/(4*(a:ℝ)*b)+Real.pi/(4*(a:ℝ)*b)))/
         (|(2*(n:ℝ)+1)*Real.pi*((a:ℝ)+b)| *u)) := by
  let P := Real.pi*(a:ℝ)
  let Q := Real.pi*(b:ℝ)
  let AA := 2*(a:ℝ)
  let BB := 2*(b:ℝ)
  let N := (2*(n:ℝ)+1)*Real.pi
  let W := abelW n
  let A := 1/(AA*BB)+(P/(AA^2*BB)+Q/(AA*BB^2))
  let K := fun x : ℝ=>ψ x*leadDen P Q x
  let R := fun x : ℝ=>K x*Real.cos (N*((a:ℝ)-b)*x)
  let S := fun x : ℝ=>K x*Real.cos (N*((a:ℝ)+b)*x)
  have haR : 0<(a:ℝ) := by positivity
  have hbR : 0<(b:ℝ) := by positivity
  have hN : 0<N := by dsimp [N]; positivity
  have hS (x : ℝ) (hx : x∈Icc u v) :
      AA*x≤Real.sin (P*x) ∧ BB*x≤Real.sin (Q*x) := by
    have hx0 : 0<x := hu.trans_le hx.1
    have hax : 0<(a:ℝ)*x := mul_pos haR hx0
    have hbx : 0<(b:ℝ)*x := mul_pos hbR hx0
    have hax2 : (a:ℝ)*x≤1/2 := (mul_le_mul_of_nonneg_left hx.2 haR.le).trans hva
    have hbx2 : (b:ℝ)*x≤1/2 := (mul_le_mul_of_nonneg_left hx.2 hbR.le).trans hvb
    simpa only [AA,BB,P,Q,mul_assoc] using
      (show 2*((a:ℝ)*x)≤Real.sin (Real.pi*((a:ℝ)*x)) ∧ 2*((b:ℝ)*x)≤Real.sin (Real.pi*((b:ℝ)*x)) from
        ⟨(halfcell_sin_bounds _ hax hax2).1,(halfcell_sin_bounds _ hbx hbx2).1⟩)
  have hωm : N*((a:ℝ)-b)≠0 := by
    apply mul_ne_zero hN.ne'
    exact sub_ne_zero.mpr (by exact_mod_cast hab)
  have hωp : N*((a:ℝ)+b)≠0 := mul_ne_zero hN.ne' (by positivity)
  have hR := oscillatory_common_lead_den ψ L P Q AA BB u v (N*((a:ℝ)-b)) 0
    (by dsimp [P]; positivity) (by dsimp [Q]; positivity)
    (by dsimp [AA]; positivity) (by dsimp [BB]; positivity) hu huv hωm hψ hroot hS
  have hS' := oscillatory_common_lead_den ψ L P Q AA BB u v (N*((a:ℝ)+b)) 0
    (by dsimp [P]; positivity) (by dsimp [Q]; positivity)
    (by dsimp [AA]; positivity) (by dsimp [BB]; positivity) hu huv hωp hψ hroot hS
  simp only [add_zero] at hR hS'
  have hRc : ContinuousOn R (Icc u v) := by
    have hK : ContinuousOn K (Icc u v) := by
      unfold K leadDen
      apply hψ.continuous.continuousOn.mul
      exact (by fun_prop : ContinuousOn (fun x : ℝ=>Real.sin (P*x)*Real.sin (Q*x)) (Icc u v)).inv₀
        (fun x hx=>mul_ne_zero (((mul_pos (show 0<AA by dsimp [AA]; positivity) (hu.trans_le hx.1)).trans_le (hS x hx).1).ne')
          (((mul_pos (show 0<BB by dsimp [BB]; positivity) (hu.trans_le hx.1)).trans_le (hS x hx).2).ne'))
    exact hK.mul (by fun_prop)
  have hSc : ContinuousOn S (Icc u v) := by
    have hK : ContinuousOn K (Icc u v) := by
      unfold K leadDen
      apply hψ.continuous.continuousOn.mul
      exact (by fun_prop : ContinuousOn (fun x : ℝ=>Real.sin (P*x)*Real.sin (Q*x)) (Icc u v)).inv₀
        (fun x hx=>mul_ne_zero (((mul_pos (show 0<AA by dsimp [AA]; positivity) (hu.trans_le hx.1)).trans_le (hS x hx).1).ne')
          (((mul_pos (show 0<BB by dsimp [BB]; positivity) (hu.trans_le hx.1)).trans_le (hS x hx).2).ne'))
    exact hK.mul (by fun_prop)
  rw [← uIcc_of_le huv] at hRc hSc
  have he (x : ℝ) : ψ x*scalarLead n ((a:ℝ)*x)*scalarLead n ((b:ℝ)*x) =
      W^2/8*(R x-S x) := by
    unfold scalarLead abelU R S K leadDen P Q N W
    rw [show (2*(n:ℝ)+1)*Real.pi*((a:ℝ)*x)=((2*(n:ℝ)+1)*Real.pi*(a:ℝ))*x by ring,
        show (2*(n:ℝ)+1)*Real.pi*((b:ℝ)*x)=((2*(n:ℝ)+1)*Real.pi*(b:ℝ))*x by ring,
        show (2*(n:ℝ)+1)*Real.pi*((a:ℝ)-b)*x=
           ((2*(n:ℝ)+1)*Real.pi*(a:ℝ))*x-((2*(n:ℝ)+1)*Real.pi*(b:ℝ))*x by ring,
        show (2*(n:ℝ)+1)*Real.pi*((a:ℝ)+b)*x=
           ((2*(n:ℝ)+1)*Real.pi*(a:ℝ))*x+((2*(n:ℝ)+1)*Real.pi*(b:ℝ))*x by ring,
        Real.cos_sub,Real.cos_add,
        show Real.pi*((a:ℝ)*x)=Real.pi*(a:ℝ)*x by ring,
        show Real.pi*((b:ℝ)*x)=Real.pi*(b:ℝ)*x by ring]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (hRc.intervalIntegrable) (hSc.intervalIntegrable)]
  rw [← mul_assoc,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)*(W^2/8))]
  have h := (abs_sub (∫ x in u..v,R x) (∫ x in u..v,S x)).trans (add_le_add hR hS')
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  have hA : A=1/(4*(a:ℝ)*b)+Real.pi/(4*(a:ℝ)*b) := by
    dsimp [A,AA,BB,P,Q]
    field_simp [haR.ne',hbR.ne']
    ring
  change (n:ℝ)*(W^2/8)*(2*((L:ℝ)*A)/(|N*((a:ℝ)-b)| *u)+2*((L:ℝ)*A)/(|N*((a:ℝ)+b)| *u))=_
  rw [hA]
  unfold W N
  ring

#print axioms common_lead_product_bound
end SineSharpLower

/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail

/-- Error from replacing the two actual tails by their leading sine
quotients, against a Lipschitz test vanishing at their common root. -/
theorem common_product_remainder_pointwise (ψ : ℝ→ℝ) (L : NNReal)
    (n a b : ℕ) (ha : 0<a) (hb : 0<b) (x : ℝ) (hx : 0<x)
    (hax : (a:ℝ)*x≤1/2) (hbx : (b:ℝ)*x≤1/2)
    (hψ : LipschitzWith L ψ) (hroot : ψ 0=0) :
    |ψ x*(cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x)-
       scalarLead n ((a:ℝ)*x)*scalarLead n ((b:ℝ)*x))|
      ≤ (L:ℝ)*abelW n^2*abelW (n+1)*
        (1/(16*(a:ℝ)^2*b)+1/(32*(a:ℝ)*b^2))/x^2 := by
  have haR : 0<(a:ℝ) := by positivity
  have hbR : 0<(b:ℝ) := by positivity
  have hW := abelW_pos n
  have hW' := abelW_pos (n+1)
  have hA := scalarLead_error n ((a:ℝ)*x) (mul_pos haR hx) hax
  have hB := scalarLead_error n ((b:ℝ)*x) (mul_pos hbR hx) hbx
  have hEa := scalarTail_abs n ((a:ℝ)*x) (mul_pos haR hx) hax
  have hEb := scalarTail_abs n ((b:ℝ)*x) (mul_pos hbR hx) hbx
  have hLa := scalarLead_abs n ((a:ℝ)*x) (mul_pos haR hx) hax
  have hψx : |ψ x|≤(L:ℝ)*x := by
    have h := hψ.dist_le_mul x 0
    simpa [Real.dist_eq,hroot,abs_of_pos hx] using h
  let Ta := cosTailError n ((a:ℝ)*x)
  let Tb := cosTailError n ((b:ℝ)*x)
  let La := scalarLead n ((a:ℝ)*x)
  let Lb := scalarLead n ((b:ℝ)*x)
  change |ψ x*(Ta*Tb-La*Lb)|≤_
  rw [show Ta*Tb-La*Lb=(Ta-La)*Tb+La*(Tb-Lb) by ring,abs_mul]
  have hsum := abs_add_le ((Ta-La)*Tb) (La*(Tb-Lb))
  rw [abs_mul,abs_mul] at hsum
  have hmul₁ := mul_le_mul hA hEb (abs_nonneg _) (by positivity : 0≤abelW n*abelW (n+1)/(8*((a:ℝ)*x)^2))
  have hmul₂ := mul_le_mul hLa hB (abs_nonneg _) (by positivity : 0≤abelW n/(4*((a:ℝ)*x)))
  have hbnd := hsum.trans (add_le_add hmul₁ hmul₂)
  refine (mul_le_mul hψx hbnd (abs_nonneg _) (by positivity : 0≤(L:ℝ)*x)).trans_eq ?_
  field_simp [haR.ne',hbR.ne',hx.ne']
  ring

theorem common_product_remainder_integral (ψ : ℝ→ℝ) (L : NNReal)
    (n a b : ℕ) (ha : 0<a) (hb : 0<b) (u v : ℝ) (hu : 0<u) (huv : u≤v)
    (hva : (a:ℝ)*v≤1/2) (hvb : (b:ℝ)*v≤1/2)
    (hψ : LipschitzWith L ψ) (hroot : ψ 0=0) :
    |(∫ x in u..v, ψ x*(cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x)-
       scalarLead n ((a:ℝ)*x)*scalarLead n ((b:ℝ)*x)))|
      ≤ (L:ℝ)*abelW n^2*abelW (n+1)*
        (1/(16*(a:ℝ)^2*b)+1/(32*(a:ℝ)*b^2))*(1/u-1/v) := by
  let C := (L:ℝ)*abelW n^2*abelW (n+1)*(1/(16*(a:ℝ)^2*b)+1/(32*(a:ℝ)*b^2))
  let F := fun x : ℝ=>ψ x*(cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x)-
       scalarLead n ((a:ℝ)*x)*scalarLead n ((b:ℝ)*x))
  have haR : 0<(a:ℝ) := by positivity
  have hbR : 0<(b:ℝ) := by positivity
  have hi : IntervalIntegrable (fun x : ℝ=>1/x^2) volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le huv]
    exact continuousOn_const.div (continuousOn_id.pow 2) (fun x hx=>pow_ne_zero _ (hu.trans_le hx.1).ne')
  have h := intervalIntegral.norm_integral_le_of_norm_le
    (f:=F) (g:=fun x : ℝ=>C*(1/x^2)) huv
    (Eventually.of_forall fun x hx=>by
      have hx0 := hu.trans hx.1
      have hax := (mul_le_mul_of_nonneg_left hx.2 haR.le).trans hva
      have hbx := (mul_le_mul_of_nonneg_left hx.2 hbR.le).trans hvb
      rw [Real.norm_eq_abs]
      have hh := common_product_remainder_pointwise ψ L n a b ha hb x hx0 hax hbx hψ hroot
      simpa only [F,C,div_eq_mul_inv,mul_assoc,one_mul] using hh) (hi.const_mul C)
  rw [Real.norm_eq_abs,intervalIntegral.integral_const_mul,invSq_integral u v hu huv] at h
  exact h

/-- Common-root actual off-diagonal integral on any nonzero positive window.
The lead contribution is oscillatory; the rest has inverse-square
integral remainder. -/
theorem common_actual_product_bound (ψ : ℝ→ℝ) (L : NNReal)
    (n a b : ℕ) (ha : 0<a) (hb : 0<b) (hab : a≠b)
    (u v : ℝ) (hu : 0<u) (huv : u≤v) (hva : (a:ℝ)*v≤1/2) (hvb : (b:ℝ)*v≤1/2)
    (hψ : LipschitzWith L ψ) (hroot : ψ 0=0) :
    |(n:ℝ)*(∫ x in u..v, ψ x*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x))| ≤
      (n:ℝ)*abelW n^2/8*
       (2*((L:ℝ)*(1/(4*(a:ℝ)*b)+Real.pi/(4*(a:ℝ)*b)))/
         (|(2*(n:ℝ)+1)*Real.pi*((a:ℝ)-b)| *u)+
        2*((L:ℝ)*(1/(4*(a:ℝ)*b)+Real.pi/(4*(a:ℝ)*b)))/
         (|(2*(n:ℝ)+1)*Real.pi*((a:ℝ)+b)| *u)) +
      (n:ℝ)*((L:ℝ)*abelW n^2*abelW (n+1)*
        (1/(16*(a:ℝ)^2*b)+1/(32*(a:ℝ)*b^2))*(1/u-1/v)) := by
  let F := fun x : ℝ=>ψ x*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x)
  let G := fun x : ℝ=>ψ x*scalarLead n ((a:ℝ)*x)*scalarLead n ((b:ℝ)*x)
  have haR : 0<(a:ℝ) := by positivity
  have hbR : 0<(b:ℝ) := by positivity
  have hv : 0<v := hu.trans_le huv
  have hC (m : ℕ) (hm : 0<m) (hmv : (m:ℝ)*v≤1/2) :
      ContinuousOn (fun x : ℝ=>cosTailError n ((m:ℝ)*x)) (Icc u v) := by
    have hmR : 0<(m:ℝ) := by positivity
    apply (scalarTail_continuousOn_positive n ((m:ℝ)*u) ((m:ℝ)*v) (by positivity) hmv).comp
      (by fun_prop)
    intro x hx
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hmR.le,mul_le_mul_of_nonneg_left hx.2 hmR.le⟩
  have hL (m : ℕ) (hm : 0<m) (hmv : (m:ℝ)*v≤1/2) :
      ContinuousOn (fun x : ℝ=>scalarLead n ((m:ℝ)*x)) (Icc u v) := by
    unfold scalarLead abelU
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    have hmR : 0<(m:ℝ) := by positivity
    have hxR : 0<(m:ℝ)*x := mul_pos hmR (hu.trans_le hx.1)
    have hx2 : (m:ℝ)*x≤1/2 := (mul_le_mul_of_nonneg_left hx.2 hmR.le).trans hmv
    have hs := (halfcell_sin_bounds _ hxR hx2).1
    exact mul_ne_zero (by norm_num) (ne_of_gt (by linarith))
  have hFi : IntervalIntegrable F volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le huv]
    exact (hψ.continuous.continuousOn.mul (hC a ha hva)).mul (hC b hb hvb)
  have hGi : IntervalIntegrable G volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le huv]
    exact (hψ.continuous.continuousOn.mul (hL a ha hva)).mul (hL b hb hvb)
  have hR := common_product_remainder_integral ψ L n a b ha hb u v hu huv hva hvb hψ hroot
  have hG := common_lead_product_bound ψ L n a b ha hb hab u v hu huv hva hvb hψ hroot
  have he : |(∫ x in u..v,F x)-(∫ x in u..v,G x)| ≤
    (L:ℝ)*abelW n^2*abelW (n+1)*(1/(16*(a:ℝ)^2*b)+1/(32*(a:ℝ)*b^2))*(1/u-1/v) := by
    rw [← intervalIntegral.integral_sub hFi hGi]
    have he (x : ℝ) : F x-G x=ψ x*(cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x)-
       scalarLead n ((a:ℝ)*x)*scalarLead n ((b:ℝ)*x)) := by unfold F G; ring
    simp_rw [he]
    exact hR
  change |(n:ℝ)*(∫ x in u..v,F x)|≤_
  rw [show (n:ℝ)*(∫ x in u..v,F x)=(n:ℝ)*(∫ x in u..v,G x)+
    (n:ℝ)*((∫ x in u..v,F x)-(∫ x in u..v,G x)) by ring]
  refine (abs_add_le _ _).trans ?_
  refine add_le_add hG ?_
  rw [abs_mul,abs_of_nonneg (show (0:ℝ)≤n by positivity)]
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)

#print axioms common_product_remainder_pointwise
#print axioms common_product_remainder_integral
#print axioms common_actual_product_bound
end SineSharpLower
