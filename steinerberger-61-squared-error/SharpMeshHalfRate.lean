/- SPDX-License-Identifier: MIT -/
import SharpOffdiagMeshGeometry
import SharpCommonFullWindow
import SharpNoncommonFullWindow
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail

/-- Fixed coprime distinct frequencies have a uniform O(1/n) bound on
each right half-mesh interval. The common root can only be at zero. -/
theorem coprime_halfmesh_rate (a b : ℕ) (ha : 0<a) (hb : 0<b) (hab : a≠b) (hc : a.Coprime b)
    (G : ℝ) (hG : 0≤G) (L : NNReal) :
    ∃ K : ℝ, 0≤K ∧ ∀ (ψ : ℝ→ℝ) (_hψ : LipschitzWith L ψ)
      (_hroot : ψ 0=0) (_hψval : ∀ x, |ψ x|≤G) (n j : ℕ)
      (_hn : 2≤n) (_hnD : 2*a*b≤n) (_hj : j<a*b),
      |(n:ℝ)*(∫ x in ((j:ℝ)/((a:ℝ)*b))..((j:ℝ)/((a:ℝ)*b)+1/(2*(a:ℝ)*b)),
          ψ x*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x))|≤K/(n:ℝ) := by
  let P := 1/(2*(a:ℝ)*b)
  let C := (L:ℝ)*(diagonalNearConst+(1/(4*(a:ℝ)*b)+Real.pi/(4*(a:ℝ)*b))/(4*Real.pi)+
    (1/(16*(a:ℝ)^2*b)+1/(32*(a:ℝ)*b^2)))
  let F (a b : ℕ) := (G*(1/((2*P)*(2*P)))+(L:ℝ)*(1/((2*P)*(2*P)))+
    G*(Real.pi*(a:ℝ)/((2*P)^2*(2*P))+Real.pi*(b:ℝ)/((2*P)*(2*P)^2)))/(4*Real.pi)+
      G*(1/(16*P^2*P)+1/(32*P*P^2))+G*(1+diagonalNearConst)/(4*P)
  have hP : 0<P := by dsimp [P]; positivity
  have hDn := diagonalNearConst_nonneg
  have hC : 0≤C := by dsimp [C]; positivity
  have hF (a b : ℕ) : 0≤F a b := by dsimp [F]; positivity
  refine ⟨C+F a b+F b a,by positivity,?_⟩
  intro ψ hψ hroot hψval n j hn hnD hj
  let r := (j:ℝ)/((a:ℝ)*b)
  let v := r+P
  have haR : (1:ℝ)≤a := by exact_mod_cast ha
  have hbR : (1:ℝ)≤b := by exact_mod_cast hb
  have hP1 : P≤1 := by
    dsimp [P]
    apply (div_le_iff₀ (by positivity : 0<2*(a:ℝ)*b)).2
    nlinarith [mul_le_mul haR hbR (by norm_num : (0:ℝ)≤1) (by positivity : 0≤(a:ℝ))]
  have hr : 0≤r := by dsimp [r]; positivity
  have hv : v≤1 := by
    have hjR : (j:ℝ)+1≤(a:ℝ)*b := by exact_mod_cast (Nat.succ_le_of_lt hj)
    unfold v r P
    have hev : (j:ℝ)/((a:ℝ)*b)+1/(2*(a:ℝ)*b)=((j:ℝ)+1/2)/((a:ℝ)*b) := by ring
    rw [hev]
    apply (div_le_iff₀ (by positivity : 0<(a:ℝ)*b)).2
    linarith
  have hcut : r+1/(n:ℝ)≤v := by
    change r+1/(n:ℝ)≤r+P
    apply add_le_add_right
    unfold P
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hnD)
  have hQb : P≤1/(2*(b:ℝ)) := by
    unfold P
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right haR (show 0≤(b:ℝ) by positivity)]
  have hQa : P≤1/(2*(a:ℝ)) := by
    unfold P
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hbR (show 0≤(a:ℝ) by positivity)]
  have hga (x : ℝ) (hx : x∈Icc r v) := mesh_one_mode_gap a b j ha hb x hx.1 hx.2
  have hgb (x : ℝ) (hx : x∈Icc r v) : (a∣j → circleGap ((b:ℝ)*x)=(b:ℝ)*(x-r)) ∧
      (¬a∣j → 1/(2*(a:ℝ))≤circleGap ((b:ℝ)*x)) := by
    have h := mesh_one_mode_gap b a j hb ha x (by simpa [r,mul_comm] using hx.1) (by
      have hh := hx.2
      dsimp [v,r,P] at hh
      convert hh using 1 <;> first | rfl | ring)
    simpa only [r,mul_comm (b:ℝ) (a:ℝ)] using h
  have hgaP (x : ℝ) (hx : x∈Icc r v) : P*(x-r)≤circleGap ((a:ℝ)*x) := by
    have ht : 0≤x-r := sub_nonneg.mpr hx.1
    have ht1 : x-r≤1 := by linarith [hx.2]
    by_cases hd : b∣j
    · rw [(hga x hx).1 hd]
      exact mul_le_mul_of_nonneg_right (hP1.trans haR) ht
    · exact (mul_le_of_le_one_right hP.le ht1).trans (hQb.trans ((hga x hx).2 hd))
  have hgbP (x : ℝ) (hx : x∈Icc r v) : P*(x-r)≤circleGap ((b:ℝ)*x) := by
    have ht : 0≤x-r := sub_nonneg.mpr hx.1
    have ht1 : x-r≤1 := by linarith [hx.2]
    by_cases hd : a∣j
    · rw [(hgb x hx).1 hd]
      exact mul_le_mul_of_nonneg_right (hP1.trans hbR) ht
    · exact (mul_le_of_le_one_right hP.le ht1).trans (hQa.trans ((hgb x hx).2 hd))
  have hKc : C≤C+F a b+F b a := by linarith [hF a b,hF b a]
  have hKab : F a b≤C+F a b+F b a := by linarith [hF b a]
  have hKba : F b a≤C+F a b+F b a := by linarith [hF a b]
  change |(n:ℝ)*(∫ x in r..v,ψ x*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x))|≤_
  by_cases had : a∣j
  · by_cases hbd : b∣j
    · have hj0 : j=0 := Nat.eq_zero_of_dvd_of_lt (hc.mul_dvd_of_dvd_of_dvd had hbd) hj
      have hr0 : r=0 := by simp [r,hj0]
      have hvP : v=P := by simp [v,hr0]
      rw [hr0,hvP]
      have hcut' : 1/(n:ℝ)≤P := by simpa [hr0,hvP] using hcut
      have hPa : (a:ℝ)*P≤1/2 := by
        refine (mul_le_mul_of_nonneg_left hQa (by positivity)).trans_eq ?_
        field_simp
      have hPb : (b:ℝ)*P≤1/2 := by
        refine (mul_le_mul_of_nonneg_left hQb (by positivity)).trans_eq ?_
        field_simp
      exact (common_actual_window_rate ψ L n a b hn ha hb hab P G hcut' hPa hPb hψ hroot hψval).trans
        (div_le_div_of_nonneg_right hKc (by positivity))
    · have hh := noncommon_actual_window_rate ψ L n b a hn hb ha (Ne.symm hab) P P G r v hP hP hr hcut hv
        (fun x hx=>⟨hgbP x hx,hQb.trans ((hga x hx).2 hbd)⟩) hψ hψval
      dsimp only at hh
      have he (x : ℝ) : ψ x*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x)=
        ψ x*cosTailError n ((b:ℝ)*x)*cosTailError n ((a:ℝ)*x) := by ring
      simp_rw [he]
      exact hh.trans (div_le_div_of_nonneg_right hKba (by positivity))
  · have hh := noncommon_actual_window_rate ψ L n a b hn ha hb hab P P G r v hP hP hr hcut hv
      (fun x hx=>⟨hgaP x hx,hQa.trans ((hgb x hx).2 had)⟩) hψ hψval
    dsimp only at hh
    exact hh.trans (div_le_div_of_nonneg_right hKab (by positivity))
#print axioms coprime_halfmesh_rate
end SineSharpLower
