/- SPDX-License-Identifier: MIT -/
import AdaptiveLocalBudget
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
namespace SineSquareTail

def adaptiveLocalConst (p A B E : ℝ) : ℝ :=
  (p*2^(p-1))*E*(4*p*A^(p-1)/(p+1)+2*B^(p-1))+
  2*(p*2^(p-1))*E^p+4*A^p/3+2*B^p

/-- The explicit scalar local comparison expression is dominated by the
three-component center model. Constants A,B,E are independent of q,n,M;
the profile bounds use A/q², B/q³ and the local discrepancy E·D/n. -/
theorem adaptiveLocal_compare_model (n M : ℕ) (hn : 0<n) (r : RationalCyclePoint)
    (p A B E G L : ℝ) (hp : 1<p) (hp2 : p≠2)
    (hA : 0≤A) (hB : 0≤B) (hE : 0≤E) (hG : 0≤G) (hL : 0≤L) :
    let q := r.1.den
    let R := adaptiveRescaledRadius n M q
    let D := adaptiveCenterD M r
    let J := adaptiveJ p R
    let e := E/(n:ℝ)*D
    G*(p*2^(p-1))*(e*(4*p*(A/(q:ℝ)^2)^(p-1)/(p+1)+
      2*(B/(q:ℝ)^3)^(p-1)*J)+2*R*e^p)+
      (L/(n:ℝ))*(4*(A/(q:ℝ)^2)^p/3+2*(B/(q:ℝ)^3)^p*J)≤
      (G+L)*adaptiveLocalConst p A B E*adaptiveCenterModel n M p r := by
  let q := r.1.den
  let R := adaptiveRescaledRadius n M q
  let D := adaptiveCenterD M r
  let J := adaptiveJ p R
  let e := E/(n:ℝ)*D
  let Cp := p*2^(p-1)
  let X1 := (q:ℝ)^(-2*(p-1))*D/(n:ℝ)
  let X2 := ((q:ℝ)^(-3*(p-1))*J)*D/(n:ℝ)
  let X3 := R*D^p/(n:ℝ)^p
  let a1 := Cp*E*(4*p*A^(p-1)/(p+1))
  let a2 := Cp*E*(2*B^(p-1))
  let a3 := 2*Cp*E^p
  let b1 := 4*A^p/3
  let b2 := 2*B^p
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hq0 : 0<(q:ℝ) := by exact_mod_cast Rat.den_pos r.1
  have hq1 : 1≤(q:ℝ) := by exact_mod_cast Rat.den_pos r.1
  have hp0 : 0<p := by linarith
  have hD : 1≤D := adaptiveCenterD_ge_one M r
  have hD0 : 0≤D := by linarith
  have hJ : 0≤J := adaptiveJ_nonneg hp2
  have hR : 0≤R := by unfold R adaptiveRescaledRadius; positivity
  have hX1 : 0≤X1 := by unfold X1; positivity
  have hX2 : 0≤X2 := by unfold X2; positivity
  have hX3 : 0≤X3 := by unfold X3; positivity
  have ha1 : 0≤a1 := by unfold a1 Cp; positivity
  have ha2 : 0≤a2 := by unfold a2 Cp; positivity
  have ha3 : 0≤a3 := by unfold a3 Cp; positivity
  have hb1 : 0≤b1 := by unfold b1; positivity
  have hb2 : 0≤b2 := by unfold b2; positivity
  have hpow2 (s : ℝ) : (A/(q:ℝ)^2)^s=A^s*(q:ℝ)^(-2*s) := by
    rw [Real.div_rpow hA (sq_nonneg _),← Real.rpow_natCast,← Real.rpow_mul hq0.le]
    rw [show (-2:ℝ)*s= -(2*s) by ring,Real.rpow_neg hq0.le,div_eq_mul_inv]
    norm_num
  have hpow3 (s : ℝ) : (B/(q:ℝ)^3)^s=B^s*(q:ℝ)^(-3*s) := by
    rw [Real.div_rpow hB (by positivity),← Real.rpow_natCast,← Real.rpow_mul hq0.le]
    rw [show (-3:ℝ)*s= -(3*s) by ring,Real.rpow_neg hq0.le,div_eq_mul_inv]
    norm_num
  have hepow : e^p=E^p*D^p/(n:ℝ)^p := by
    unfold e
    rw [Real.mul_rpow (div_nonneg hE hn0.le) hD0,Real.div_rpow hE hn0.le]
    ring
  have hGpart :
      G*Cp*(e*(4*p*(A/(q:ℝ)^2)^(p-1)/(p+1)+2*(B/(q:ℝ)^3)^(p-1)*J)+2*R*e^p)=
      G*(a1*X1+a2*X2+a3*X3) := by
    rw [hpow2,hpow3,hepow]
    unfold e a1 a2 a3 X1 X2 X3
    ring
  have hLip1 : (q:ℝ)^(-2*p)/(n:ℝ)≤X1 := by
    unfold X1
    apply div_le_div_of_nonneg_right _ hn0.le
    exact (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg hq0.le _) hD)
  have hLip2 : (q:ℝ)^(-3*p)*J/(n:ℝ)≤X2 := by
    unfold X2
    apply div_le_div_of_nonneg_right _ hn0.le
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)) hJ).trans
      (le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg hq0.le _) hJ) hD)
  have hLpart : (L/(n:ℝ))*(4*(A/(q:ℝ)^2)^p/3+2*(B/(q:ℝ)^3)^p*J)≤
      L*(b1*X1+b2*X2) := by
    rw [hpow2,hpow3]
    calc
      _ = L*(b1*((q:ℝ)^(-2*p)/(n:ℝ))+b2*((q:ℝ)^(-3*p)*J/(n:ℝ))) := by
        unfold b1 b2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hLip1 hb1) (mul_le_mul_of_nonneg_left hLip2 hb2)) hL
  change _ ≤ (G+L)*adaptiveLocalConst p A B E*adaptiveCenterModel n M p r
  rw [hGpart]
  have hK : adaptiveLocalConst p A B E=a1+a2+a3+b1+b2 := by
    unfold adaptiveLocalConst a1 a2 a3 b1 b2 Cp
    ring
  have hmodel : adaptiveCenterModel n M p r=X1+X2+X3 := rfl
  rw [hK,hmodel]
  have hAmodel : a1*X1+a2*X2+a3*X3≤(a1+a2+a3+b1+b2)*(X1+X2+X3) := by
    have hX : 0≤X1+X2+X3 := by positivity
    calc
      _ ≤ a1*(X1+X2+X3)+a2*(X1+X2+X3)+a3*(X1+X2+X3) :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (by linarith) ha1)
          (mul_le_mul_of_nonneg_left (by linarith) ha2))
          (mul_le_mul_of_nonneg_left (by linarith) ha3)
      _ ≤ _ := by nlinarith [mul_nonneg hb1 hX,mul_nonneg hb2 hX]
  have hBmodel : b1*X1+b2*X2≤(a1+a2+a3+b1+b2)*(X1+X2+X3) := by
    have hX : 0≤X1+X2+X3 := by positivity
    calc
      _ ≤ b1*(X1+X2+X3)+b2*(X1+X2+X3) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) hb1)
          (mul_le_mul_of_nonneg_left (by linarith) hb2)
      _ ≤ _ := by nlinarith [mul_nonneg ha1 hX,mul_nonneg ha2 hX,mul_nonneg ha3 hX]
  calc
    _ ≤ G*(a1*X1+a2*X2+a3*X3)+L*(b1*X1+b2*X2) :=
      add_le_add le_rfl hLpart
    _ ≤ G*((a1+a2+a3+b1+b2)*(X1+X2+X3))+L*((a1+a2+a3+b1+b2)*(X1+X2+X3)) :=
      add_le_add (mul_le_mul_of_nonneg_left hAmodel hG) (mul_le_mul_of_nonneg_left hBmodel hL)
    _ = _ := by ring

#print axioms adaptiveLocal_compare_model
end SineSquareTail
