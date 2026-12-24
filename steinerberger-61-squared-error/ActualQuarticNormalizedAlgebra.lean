/- SPDX-License-Identifier: MIT -/
import ActualQuarticBLNormCutoff
set_option warningAsError true
noncomputable section
namespace SineSquareTail
theorem normalized_quotient_diff_bound (x y a b δ X h : ℝ) (hδ : 0<δ)
    (ha : δ≤a) (hb : δ≤b) (hy : |y|≤X)
    (hxy : |x-y|≤h) (hab : |a-b|≤h) :
    |x/a-y/b|≤h/δ+X*h/δ^2 := by
  have ha0 : 0<a := hδ.trans_le ha
  have hb0 : 0<b := hδ.trans_le hb
  have hX : 0≤X := (abs_nonneg _).trans hy
  have hh : 0≤h := (abs_nonneg _).trans hxy
  have he : x/a-y/b=(x-y)/a+y*(b-a)/(a*b) := by field_simp; ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos ha0,abs_div,abs_mul,abs_sub_comm b a,abs_of_pos (mul_pos ha0 hb0)]
  apply add_le_add
  · exact (div_le_div_of_nonneg_right hxy ha0.le).trans (div_le_div_of_nonneg_left hh hδ ha)
  · have hmul : |y| * |a-b|≤X*h := mul_le_mul hy hab (abs_nonneg _) hX
    have hden : δ^2≤a*b := by rw [pow_two]; exact mul_le_mul ha hb hδ.le ha0.le
    exact (div_le_div_of_nonneg_right hmul (mul_nonneg ha0.le hb0.le)).trans
      (div_le_div_of_nonneg_left (mul_nonneg hX hh) (sq_pos_of_pos hδ) hden)
theorem normalized_product_diff_bound (x y u v X U h : ℝ)
    (hx : |x|≤X) (hv : |v|≤U) (hxy : |x-y|≤h) (huv : |u-v|≤h) :
    |x*u-y*v|≤(X+U)*h := by
  have he : x*u-y*v=x*(u-v)+(x-y)*v := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have h1 := mul_le_mul hx huv (abs_nonneg _) ((abs_nonneg _).trans hx)
  have h2 := mul_le_mul hxy hv (abs_nonneg _) ((abs_nonneg _).trans hxy)
  nlinarith

/-- Quantitative stability of normalized scaled discrepancies. D,E are the
raw scaled test and total-mass discrepancies, U is the target test, a,b are
finite and target masses respectively. Both mass scales stay above δ. -/
theorem normalized_scaled_diff_perturbation
    (D D' E E' U U' a a' b b' δ C B h : ℝ)
    (hδ : 0<δ) (ha : δ≤a) (ha' : δ≤a') (hb : δ≤b) (hb' : δ≤b')
    (hD' : |D'|≤C) (hE : |E|≤C) (hE' : |E'|≤C)
    (hU' : |U'|≤B)
    (hDD : |D-D'|≤h) (hEE : |E-E'|≤h) (hUU : |U-U'|≤h)
    (haa : |a-a'|≤h) (hbb : |b-b'|≤h) :
    |(D-U*E/b)/a-(D'-U'*E'/b')/a'|≤
      (h+((C+B)*h)/δ+(B*C)*h/δ^2)/δ+(C+B*C/δ)*h/δ^2 := by
  have hC : 0≤C := (abs_nonneg _).trans hE
  have hB : 0≤B := (abs_nonneg _).trans hU'
  have hprod : |U*E-U'*E'|≤(C+B)*h := by
    rw [mul_comm U E,mul_comm U' E']
    exact normalized_product_diff_bound E E' U U' C B h hE hU' hEE hUU
  have hprod' : |U'*E'|≤B*C := by rw [abs_mul]; exact mul_le_mul hU' hE' (abs_nonneg _) hB
  have hh : 0≤h := (abs_nonneg _).trans hDD
  have he : |U*E/b-U'*E'/b'|≤((C+B)*h)/δ+(B*C)*h/δ^2 := by
    -- sharpen separately the two perturbation contributions.
    have hb0 : 0<b := hδ.trans_le hb
    have hb0' : 0<b' := hδ.trans_le hb'
    have heq : U*E/b-U'*E'/b'=(U*E-U'*E')/b+(U'*E')*(b'-b)/(b*b') := by field_simp; ring
    rw [heq]
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos hb0,abs_div,abs_mul,abs_sub_comm b' b,abs_of_pos (mul_pos hb0 hb0')]
    apply add_le_add
    · exact (div_le_div_of_nonneg_right hprod hb0.le).trans
        (div_le_div_of_nonneg_left (mul_nonneg (add_nonneg hC hB) hh) hδ hb)
    · have hmul : |U'*E'| * |b-b'|≤(B*C)*h := mul_le_mul hprod' hbb (abs_nonneg _) (mul_nonneg hB hC)
      have hden : δ^2≤b*b' := by rw [pow_two]; exact mul_le_mul hb hb' hδ.le hb0.le
      exact (div_le_div_of_nonneg_right hmul (mul_nonneg hb0.le hb0'.le)).trans
        (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hB hC) hh) (sq_pos_of_pos hδ) hden)
  have hnum : |D-U*E/b-(D'-U'*E'/b')|≤h+((C+B)*h)/δ+(B*C)*h/δ^2 := by
    have hEq : D-U*E/b-(D'-U'*E'/b')=(D-D')-(U*E/b-U'*E'/b') := by ring
    rw [hEq]
    linarith [abs_sub (D-D') (U*E/b-U'*E'/b')]
  have hnum' : |D'-U'*E'/b'|≤C+B*C/δ := by
    apply (abs_sub _ _).trans
    rw [abs_div,abs_of_pos (hδ.trans_le hb')]
    exact add_le_add hD' ((div_le_div_of_nonneg_right hprod' ((hδ.trans_le hb').le)).trans
      (div_le_div_of_nonneg_left (mul_nonneg hB hC) hδ hb'))
  have hn0 : 0≤h+((C+B)*h)/δ+(B*C)*h/δ^2 := by positivity
  have ha0 : 0<a := hδ.trans_le ha
  have ha0' : 0<a' := hδ.trans_le ha'
  have heq : (D-U*E/b)/a-(D'-U'*E'/b')/a'=
      (D-U*E/b-(D'-U'*E'/b'))/a+(D'-U'*E'/b')*(a'-a)/(a*a') := by field_simp; ring
  rw [heq]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos ha0,abs_div,abs_mul,abs_sub_comm a' a,abs_of_pos (mul_pos ha0 ha0')]
  apply add_le_add
  · exact (div_le_div_of_nonneg_right hnum ha0.le).trans (div_le_div_of_nonneg_left hn0 hδ ha)
  · have hx : 0≤C+B*C/δ := by positivity
    have hm : |D'-U'*E'/b'| * |a-a'|≤(C+B*C/δ)*h :=
      mul_le_mul hnum' haa (abs_nonneg _) hx
    have hden : δ^2≤a*a' := by rw [pow_two]; exact mul_le_mul ha ha' hδ.le ha0.le
    exact (div_le_div_of_nonneg_right hm (mul_nonneg ha0.le ha0'.le)).trans
      (div_le_div_of_nonneg_left (mul_nonneg hx hh) (sq_pos_of_pos hδ) hden)
#print axioms normalized_scaled_diff_perturbation
end SineSquareTail
