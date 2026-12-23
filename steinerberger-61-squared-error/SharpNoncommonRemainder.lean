/- SPDX-License-Identifier: MIT -/
import SharpNoncommonLead
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail

/-- Actual two-tail remainder on a simple-root side, assuming positive
circle-gap lower bounds. These bounds are checked geometrically later. -/
theorem noncommon_remainder_pointwise (ψ : ℝ→ℝ) (n a b : ℕ)
    (P Q G x t : ℝ) (hP : 0<P) (hQ : 0<Q) (ht : 0<t) (ht1 : t≤1)
    (ha : P*t≤circleGap ((a:ℝ)*x)) (hb : Q≤circleGap ((b:ℝ)*x))
    (hψ : |ψ x|≤G) :
    |ψ x*(cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x)-
       scalarLead n ((a:ℝ)*x)*scalarLead n ((b:ℝ)*x))|
      ≤ G*abelW n^2*abelW (n+1)*(1/(16*P^2*Q)+1/(32*P*Q^2))/t^2 := by
  let da := circleGap ((a:ℝ)*x)
  let db := circleGap ((b:ℝ)*x)
  have hda : 0<da := (mul_pos hP ht).trans_le ha
  have hdb : 0<db := hQ.trans_le hb
  have hW := abelW_pos n
  have hW' := abelW_pos (n+1)
  have hG := (abs_nonneg _).trans hψ
  have hA := scalarLead_error_global n ((a:ℝ)*x) hda
  have hB := scalarLead_error_global n ((b:ℝ)*x) hdb
  have hEb : |cosTailError n ((b:ℝ)*x)|≤abelW n/(2*db) := by
    rw [scalarTail_eq_gap n ((b:ℝ)*x) hdb]
    exact scalarTail_abs n db hdb (circleGap_bounds _).2
  have hLa : |scalarLead n ((a:ℝ)*x)|≤abelW n/(4*da) := by
    rw [scalarLead_eq_gap n ((a:ℝ)*x)]
    exact scalarLead_abs n da hda (circleGap_bounds _).2
  let Ta := cosTailError n ((a:ℝ)*x)
  let Tb := cosTailError n ((b:ℝ)*x)
  let La := scalarLead n ((a:ℝ)*x)
  let Lb := scalarLead n ((b:ℝ)*x)
  change |ψ x*(Ta*Tb-La*Lb)|≤_
  rw [show Ta*Tb-La*Lb=(Ta-La)*Tb+La*(Tb-Lb) by ring,abs_mul]
  have hsum := abs_add_le ((Ta-La)*Tb) (La*(Tb-Lb))
  rw [abs_mul,abs_mul] at hsum
  have ha' : |Ta-La|≤abelW n*abelW (n+1)/(8*(P*t)^2) :=
    hA.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by gcongr))
  have hb' : |Tb-Lb|≤abelW n*abelW (n+1)/(8*Q^2) :=
    hB.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
  have hEb' : |Tb|≤abelW n/(2*Q) :=
    hEb.trans (div_le_div_of_nonneg_left hW.le (by positivity) (by gcongr))
  have hLa' : |La|≤abelW n/(4*(P*t)) :=
    hLa.trans (div_le_div_of_nonneg_left hW.le (by positivity) (by gcongr))
  have hLa'' : |La|≤abelW n/(4*(P*t^2)) :=
    hLa'.trans (div_le_div_of_nonneg_left hW.le (by positivity) (by
      have h : t^2≤t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hP.le) (by norm_num)))
  have hmul₁ := mul_le_mul ha' hEb' (abs_nonneg _) (by positivity : 0≤abelW n*abelW (n+1)/(8*(P*t)^2))
  have hmul₂ := mul_le_mul hLa'' hb' (abs_nonneg _) (by positivity : 0≤abelW n/(4*(P*t^2)))
  refine (mul_le_mul hψ (hsum.trans (add_le_add hmul₁ hmul₂)) (abs_nonneg _) hG).trans_eq ?_
  field_simp [hP.ne',hQ.ne',ht.ne']
  ring



theorem noncommon_remainder_integral (ψ : ℝ→ℝ) (n a b : ℕ)
    (P Q G r u v : ℝ) (hP : 0<P) (hQ : 0<Q) (hu : r<u) (huv : u≤v) (hv : v-r≤1)
    (hs : ∀ x∈Icc u v, P*(x-r)≤circleGap ((a:ℝ)*x) ∧ Q≤circleGap ((b:ℝ)*x))
    (hψ : ∀ x∈Icc u v, |ψ x|≤G) :
    |∫ x in u..v, ψ x*(cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x)-
       scalarLead n ((a:ℝ)*x)*scalarLead n ((b:ℝ)*x))|
      ≤ G*abelW n^2*abelW (n+1)*(1/(16*P^2*Q)+1/(32*P*Q^2))*(1/(u-r)-1/(v-r)) := by
  let C := G*abelW n^2*abelW (n+1)*(1/(16*P^2*Q)+1/(32*P*Q^2))
  let F := fun x : ℝ=>ψ x*(cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x)-
       scalarLead n ((a:ℝ)*x)*scalarLead n ((b:ℝ)*x))
  have hi : IntervalIntegrable (fun x : ℝ=>1/(x-r)^2) volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le huv]
    exact continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
      (fun x hx=>pow_ne_zero _ (sub_pos.mpr (hu.trans_le hx.1)).ne')
  have h := intervalIntegral.norm_integral_le_of_norm_le
    (f:=F) (g:=fun x : ℝ=>C*(1/(x-r)^2)) huv
    (Eventually.of_forall fun x hx=>by
      rw [Real.norm_eq_abs]
      have hh := noncommon_remainder_pointwise ψ n a b P Q G x (x-r) hP hQ
        (sub_pos.mpr (hu.trans hx.1)) (by linarith [hx.2]) (hs x (Ioc_subset_Icc_self hx)).1
        (hs x (Ioc_subset_Icc_self hx)).2 (hψ x (Ioc_subset_Icc_self hx))
      simpa only [F,C,div_eq_mul_inv,mul_assoc,one_mul] using hh) (hi.const_mul C)
  have hshift : (∫ x in u..v,1/(x-r)^2) = ∫ x in (u-r)..(v-r),1/x^2 :=
    intervalIntegral.integral_comp_sub_right (f:=fun x : ℝ=>1/x^2) r
  rw [Real.norm_eq_abs,intervalIntegral.integral_const_mul,hshift,
    invSq_integral (u-r) (v-r) (sub_pos.mpr hu) (sub_le_sub_right huv _)] at h
  exact h

#print axioms noncommon_remainder_pointwise
#print axioms noncommon_remainder_integral
end SineSharpLower
