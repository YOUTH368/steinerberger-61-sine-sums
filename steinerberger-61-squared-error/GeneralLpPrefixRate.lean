/- SPDX-License-Identifier: MIT -/
import GeneralLpUniformEnvelope
import GeneralLpKernelRate
set_option warningAsError true
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

def kernelMicroscopicConst : ℝ := 1+4*Real.pi^2+Real.pi^3/12

theorem kernelMicroscopicConst_pos : 0<kernelMicroscopicConst := by
  unfold kernelMicroscopicConst
  positivity

theorem cosTailError_scaled_error_radius_bound (n : ℕ) (hn : 0<n) (y Z : ℝ) (hy : y≠0)
    (hhalf : |y|≤(n:ℝ)/2) (hZ : 1≤Z) (hyZ : |y|≤Z) :
    |cosTailError n (y/(n:ℝ))-cosTailErrorProfile y|≤kernelMicroscopicConst*Z^2/(n:ℝ) := by
  have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hZ0 : 0≤Z := by linarith
  have hy2 : |y|^2≤Z^2 := by nlinarith [abs_nonneg y]
  have hZ2 : 1≤Z^2 := by nlinarith
  have h := cosTailError_scaled_error_bound n hn y hy hhalf
  refine h.trans ?_
  rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi),
    abs_mul,abs_of_pos Real.pi_pos,abs_div,abs_of_pos hnR]
  simp only [mul_pow,div_pow]
  have h1 : (2*Real.pi)^2*|y|^2/(n:ℝ)≤4*Real.pi^2*Z^2/(n:ℝ) := by
    apply div_le_div_of_nonneg_right _ hnR.le
    nlinarith [mul_le_mul_of_nonneg_left hy2 (by positivity : 0≤Real.pi^2)]
  have h2 : 1/(n:ℝ)≤Z^2/(n:ℝ) := div_le_div_of_nonneg_right hZ2 hnR.le
  have h3 : Real.pi*(Real.pi^2*(|y|^2/(n:ℝ)^2))/12≤Real.pi^3*Z^2/(12*(n:ℝ)) := by
    have hh : |y|^2/(n:ℝ)^2≤Z^2/(n:ℝ) := by
      calc
        _ ≤ Z^2/(n:ℝ)^2 := div_le_div_of_nonneg_right hy2 (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hnR (by nlinarith)
    calc
      _ ≤ Real.pi*(Real.pi^2*(Z^2/(n:ℝ)))/12 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hh (by positivity)) Real.pi_pos.le) (by norm_num)
      _ = _ := by ring
  unfold kernelMicroscopicConst
  calc
    _ ≤ 4*Real.pi^2*Z^2/(n:ℝ)+Z^2/(n:ℝ)+Real.pi^3*Z^2/(12*(n:ℝ)) :=
      add_le_add (add_le_add (by simpa only [mul_pow] using h1) h2) h3
    _ = _ := by ring

/-- Quantitative pointwise comparison of the actual finite Fourier prefix and
its microscopic resonant profile, uniform on a bounded rescaled window. -/
theorem centeredErrorPrefix_local_error_bound (M n : ℕ) (hM : 0<M) (hn : 0<n)
    (r δ c y R : ℝ) (_hδ : 0<δ) (hc : 0<c) (hy : y≠0) (hR : 1≤R) (hyR : |y|≤R)
    (hsep : localWindowSeparation M r δ c) (hw : |y|≤(n:ℝ)*δ) :
    |centeredErrorPrefix n M (r+y/(n:ℝ))-centeredPrefixProfile M r y| ≤
    (2/Real.pi)*(kernelMicroscopicConst*((M:ℝ)*R)^2/(n:ℝ)+1/(c*(n:ℝ))) := by
  have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hMR : 1≤(M:ℝ)*R := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM) hR
  have ht : |y/(n:ℝ)|≤δ := by
    rw [abs_div,abs_of_pos hnR]
    exact (div_le_iff₀ hnR).2 (by linarith)
  let D := kernelMicroscopicConst*((M:ℝ)*R)^2/(n:ℝ)+1/(c*(n:ℝ))
  have hD : 0≤D := by dsimp [D]; positivity [kernelMicroscopicConst_pos]
  have hf (m : ℕ) (hm : m<M) :
      |cosTailError n (((m:ℝ)+1)*(r+y/(n:ℝ)))-localModeProfile m r y|≤D := by
    classical
    unfold localModeProfile
    have ha : 0<(m:ℝ)+1 := by positivity
    have ham : (m:ℝ)+1≤(M:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hm)
    by_cases hr : ((m:ℝ)+1)*r∈Set.range (Int.cast : ℤ→ℝ)
    · rw [if_pos hr]
      obtain ⟨k,hk⟩ := hr
      rw [show ((m:ℝ)+1)*(r+y/(n:ℝ))=(((m:ℝ)+1)*y)/(n:ℝ)+(k:ℝ) by rw [hk];ring,
        cosTailError_add_int]
      have hcell : |((m:ℝ)+1)*y|≤(n:ℝ)/2 := by
        rw [abs_mul,abs_of_pos ha]
        calc
          _ ≤ ((m:ℝ)+1)*((n:ℝ)*δ) := mul_le_mul_of_nonneg_left hw ha.le
          _ = (n:ℝ)*(((m:ℝ)+1)*δ) := by ring
          _ ≤ (n:ℝ)*(1/2) := mul_le_mul_of_nonneg_left (hsep.1 m hm) hnR.le
          _ = _ := by ring
      have hZ : |((m:ℝ)+1)*y|≤(M:ℝ)*R := by
        rw [abs_mul,abs_of_pos ha]
        exact mul_le_mul ham hyR (abs_nonneg _) (Nat.cast_nonneg _)
      have hh := cosTailError_scaled_error_radius_bound n hn (((m:ℝ)+1)*y) ((M:ℝ)*R)
        (mul_ne_zero ha.ne' hy) hcell hMR hZ
      exact hh.trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg hr,sub_zero]
      have hh := cosTailError_far_le_inv n hn _ c hc (hsep.2 m hm hr _ ht)
      exact hh.trans (le_add_of_nonneg_left (by positivity [kernelMicroscopicConst_pos]))
  unfold centeredErrorPrefix centeredPrefixProfile
  rw [← mul_sub,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact weighted_prefix_abs_le M _ D hD hf

#print axioms cosTailError_scaled_error_radius_bound
#print axioms centeredErrorPrefix_local_error_bound
end SineSquareTail
