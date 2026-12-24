/- SPDX-License-Identifier: MIT -/
import OneModeActualScalarCorrection
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Interval
namespace SingleModeSuperquadratic
open Stein61 Stein61Rate SineSquareTail

/-- Initial half-cell has the exact first correction up to O(1/n). -/
theorem scaled_initial_half_cell_error (n : ℕ) (hn : 0<n) (y : ℝ) :
    |(n:ℝ)*initialHalfCell n y-Real.cos (2*Real.pi*y)/2|≤
      (|2*Real.pi*y|+1)/(4*(n:ℝ)) := by
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  let A := 2*Real.pi*y
  let f (x : ℝ) := ((n:ℝ)/((n:ℝ)+x))*Real.cos ((A/(n:ℝ))*((n:ℝ)+x))
  have he : (n:ℝ)*initialHalfCell n y = (∫ x in (0:ℝ)..1/2,f x) := by
    unfold initialHalfCell
    rw [←intervalIntegral.integral_const_mul]
    have h := intervalIntegral.integral_comp_add_left (a:=(0:ℝ)) (b:=(1/2:ℝ))
      (fun x=> (n:ℝ)*(Real.cos ((A/(n:ℝ))*x)/x)) (n:ℝ)
    rw [add_zero] at h
    change (∫ x in (n:ℝ)..(n:ℝ)+1/2, (n:ℝ)*(Real.cos ((A/(n:ℝ))*x)/x))=_
    rw [←h]
    apply intervalIntegral.integral_congr
    intro x _
    unfold f
    ring
  have hf : IntervalIntegrable f volume (0:ℝ) (1/2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    unfold f
    apply ContinuousOn.mul
    · exact continuous_const.continuousOn.div
        (show Continuous (fun x:ℝ=>(n:ℝ)+x) by fun_prop).continuousOn
        (fun x hx=>by linarith [hx.1])
    · exact (show Continuous (fun x:ℝ=>Real.cos ((A/(n:ℝ))*((n:ℝ)+x))) by fun_prop).continuousOn
  have hg : IntervalIntegrable (fun _ : ℝ=>Real.cos A) volume 0 (1/2) :=
    intervalIntegrable_const
  have hcos : (∫ _ : ℝ in (0:ℝ)..1/2,Real.cos A)=Real.cos A/2 := by
    rw [intervalIntegral.integral_const]
    simp
    ring
  rw [he,show 2*Real.pi*y=A by rfl,←hcos,←intervalIntegral.integral_sub hf hg,←Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=(|A|+1)/(2*(n:ℝ))) ?_).trans_eq ?_
  · intro x hx
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1/2)] at hx
    have hx0 : 0≤x := hx.1.le
    have hden : 0<(n:ℝ)+x := by positivity
    let R := (n:ℝ)/((n:ℝ)+x)
    have hR0 : 0≤R := by unfold R;positivity
    have hR1 : R≤1 := (div_le_one hden).2 (by linarith)
    have harg : (A/(n:ℝ))*((n:ℝ)+x)=A+(A/(n:ℝ))*x := by field_simp [hn0.ne']
    have h1 : |Real.cos ((A/(n:ℝ))*((n:ℝ)+x))-Real.cos A|≤
        |A|/(2*(n:ℝ)) := by
      refine (Real.abs_cos_sub_cos_le _ _).trans ?_
      rw [harg,add_sub_cancel_left,abs_mul,abs_div,abs_of_pos hn0,abs_of_nonneg hx0]
      have h := mul_le_mul_of_nonneg_left hx.2 (by positivity : 0≤ |A|/(n:ℝ))
      convert h using 1
      ring
    have h2 : |R-1|≤1/(2*(n:ℝ)) := by
      rw [show R-1= -(x/((n:ℝ)+x)) by unfold R; field_simp [hden.ne'];ring,abs_neg,abs_of_nonneg (by positivity)]
      calc
        _ ≤ (1/2)/((n:ℝ)+x) := div_le_div_of_nonneg_right hx.2 hden.le
        _ ≤ (1/2)/(n:ℝ) := div_le_div_of_nonneg_left (by norm_num) hn0 (by linarith)
        _ = _ := by ring
    rw [Real.norm_eq_abs]
    change |R*Real.cos ((A/(n:ℝ))*((n:ℝ)+x))-Real.cos A|≤_
    rw [show R*Real.cos ((A/(n:ℝ))*((n:ℝ)+x))-Real.cos A=
      R*(Real.cos ((A/(n:ℝ))*((n:ℝ)+x))-Real.cos A)+(R-1)*Real.cos A by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hR0,abs_mul]
    calc
      _ ≤ 1*(|A|/(2*(n:ℝ)))+(1/(2*(n:ℝ)))*1 :=
        add_le_add (mul_le_mul hR1 h1 (abs_nonneg _) (by norm_num))
          (mul_le_mul h2 (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
      _ = _ := by ring
  · rw [sub_zero,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    unfold A
    ring

/-- One-mode pointwise first scalar correction for actual profile definitions.
The sign is positive because cosTailError and cosTailErrorProfile are the
negatives of the tail and kernel used in the paper convention. -/
theorem actual_scalar_first_correction_limit (y : ℝ) (hy : y≠0) :
    Tendsto (fun n : ℕ=>(n:ℝ)*(cosTailError n (y/(n:ℝ))-cosTailErrorProfile y))
      atTop (𝓝 (Real.cos (2*Real.pi*y)/2)) := by
  let A := 2*Real.pi*y
  let C := |A|/4+1/2+A^2/(48* |y|)+(|A|+1)/4
  have hC : 0≤C := by unfold C; positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (max (2* |y|+1) (C/ε))
  refine ⟨N,fun n hn=>?_⟩
  have hnR : (N:ℝ)≤n := by exact_mod_cast hn
  have hny : 2* |y|+1 < (n:ℝ) := ((le_max_left _ _).trans_lt hN).trans_le hnR
  have hn0 : 0<(n:ℝ) := by linarith [abs_nonneg y]
  have hnpos : 0<n := by exact_mod_cast hn0
  have hcell : |y|/(n:ℝ)≤1/2 := (div_le_iff₀ hn0).2 (by linarith)
  have h1 := actual_scalar_correction_remainder n hnpos y hy hcell
  have h2 := scaled_initial_half_cell_error n hnpos y
  have he : |(n:ℝ)*(cosTailError n (y/(n:ℝ))-cosTailErrorProfile y)-Real.cos (2*Real.pi*y)/2|≤C/(n:ℝ) := by
    calc
      _ ≤ |(n:ℝ)*(cosTailError n (y/(n:ℝ))-cosTailErrorProfile y)-(n:ℝ)*initialHalfCell n y|+
            |(n:ℝ)*initialHalfCell n y-Real.cos (2*Real.pi*y)/2| := by
        rw [show (n:ℝ)*(cosTailError n (y/(n:ℝ))-cosTailErrorProfile y)-Real.cos (2*Real.pi*y)/2=
          ((n:ℝ)*(cosTailError n (y/(n:ℝ))-cosTailErrorProfile y)-(n:ℝ)*initialHalfCell n y)+
            ((n:ℝ)*initialHalfCell n y-Real.cos (2*Real.pi*y)/2) by ring]
        exact abs_add_le _ _
      _ ≤ _ := (add_le_add h1 h2).trans_eq (by unfold C A;ring)
  have hCε : C/ε<(n:ℝ) := ((le_max_right _ _).trans_lt hN).trans_le hnR
  rw [Real.dist_eq]
  exact he.trans_lt ((div_lt_iff₀ hn0).2 (by
    have ht := (div_lt_iff₀ hε).1 hCε
    linarith [mul_comm ε (n:ℝ)]))

#print axioms scaled_initial_half_cell_error
#print axioms actual_scalar_first_correction_limit
end SingleModeSuperquadratic
