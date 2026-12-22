/- SPDX-License-Identifier: MIT -/
import OscillationPeriodic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
set_option warningAsError true
noncomputable section
open Filter Topology Finset
namespace SineSquareOscillation

def residuePotential (h n : ℕ) : ℝ :=
  let r : ℝ := (n % h : ℕ)
  r * (r - h) / (2 * h)

theorem residuePotential_range (h n : ℕ) (hh : 0 < h) :
   -(h:ℝ)/8 ≤ residuePotential h n ∧ residuePotential h n ≤ 0 := by
  have hr : ((n%h:ℕ):ℝ) ≤ h := by exact_mod_cast (Nat.mod_lt n hh).le
  have hr0 : (0:ℝ) ≤ (n%h:ℕ) := Nat.cast_nonneg _
  have hhR : (0:ℝ) < h := by exact_mod_cast hh
  unfold residuePotential
  constructor
  · apply (le_div_iff₀ (by positivity : (0:ℝ) < 2*(h:ℝ))).mpr
    nlinarith [sq_nonneg (2*((n%h:ℕ):ℝ)-(h:ℝ))]
  · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr0 (sub_nonpos.mpr hr)) (by positivity)

theorem residuePotential_diff (h n : ℕ) (hh : 0 < h) :
    residuePotential h (n+1) - residuePotential h n =
      centeredFraction n h + 1/(2*(h:ℝ)) := by
  have hhR : (0:ℝ) < h := by exact_mod_cast hh
  have hr := Nat.mod_lt n hh
  have hx : (n+1)%h = (n%h+1)%h := by
    rw [Nat.add_mod n 1 h, Nat.add_mod (n%h) 1 h, Nat.mod_mod]
  rw [centeredFraction_eq_mod n h hh]
  unfold residuePotential
  rw [hx]
  by_cases hc : n%h+1 < h
  · rw [Nat.mod_eq_of_lt hc, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  · have he : n%h+1=h := by omega
    have heR : ((n%h:ℕ):ℝ)+1=h := by exact_mod_cast he
    rw [he,Nat.mod_self,Nat.cast_zero]
    field_simp
    nlinarith

theorem centeredFraction_sum (h N : ℕ) (hh : 0 < h) :
    (∑ n ∈ range N, (centeredFraction n h + 1/(2*(h:ℝ)))) =
      residuePotential h N := by
  induction N with
  | zero => simp [residuePotential]
  | succ N ih =>
    rw [sum_range_succ,ih,← residuePotential_diff h N hh]
    ring

theorem centeredFraction_sum_bounds (h N : ℕ) (hh : 0 < h) :
    -(h:ℝ)/8 ≤ (∑ n ∈ range N, centeredFraction n h) + (N:ℝ)/(2*h) ∧
    (∑ n ∈ range N, centeredFraction n h) + (N:ℝ)/(2*h) ≤ 0 := by
  have he := centeredFraction_sum h N hh
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at he
  rw [mul_one_div] at he
  rw [he]
  exact residuePotential_range h N hh

#print axioms centeredFraction_sum_bounds
end SineSquareOscillation

namespace SineSquareTail
open SineSquareOscillation

private theorem mean_posAB (z : ℕ×ℕ) : 0 < reducedA z ∧ 0 < reducedB z := by
  unfold reducedA reducedB
  have hg := Nat.gcd_pos_of_pos_left (z.2+1) (Nat.succ_pos z.1)
  exact ⟨Nat.div_pos (Nat.gcd_le_left _ (Nat.succ_pos _)) hg,
    Nat.div_pos (Nat.gcd_le_right _ (Nat.succ_pos _)) hg⟩

private theorem mean_posH (z : ℕ×ℕ) : 0 < reducedH z :=
  lt_min (mean_posAB z).1 (mean_posAB z).2

private theorem mean_coeff_nonneg (j : ℕ) : 0 ≤ coeff j := by
  unfold coeff
  have hj := Nat.cast_nonneg (α := ℝ) j
  have hp := Real.pi_pos
  have hd : 0 < 4*((j:ℝ)+1)^2-1 := by nlinarith
  positivity

private theorem mean_weight_bound (z : ℕ×ℕ) :
    0 ≤ correctionWeight z ∧ correctionWeight z ≤ coeff z.1 * coeff z.2 / 2 := by
  have ha : (0:ℝ) < reducedA z := by exact_mod_cast (mean_posAB z).1
  have hb : (0:ℝ) < reducedB z := by exact_mod_cast (mean_posAB z).2
  have hh : (0:ℝ) < reducedH z := by exact_mod_cast mean_posH z
  have hha : (reducedH z:ℝ) ≤ reducedA z := by
    unfold reducedH
    exact_mod_cast min_le_left (reducedA z) (reducedB z)
  have hhb : (reducedH z:ℝ) ≤ reducedB z := by
    unfold reducedH
    exact_mod_cast min_le_right (reducedA z) (reducedB z)
  have hp : (reducedH z:ℝ)^2 ≤ (reducedA z:ℝ)*(reducedB z:ℝ) := by
    rw [pow_two]
    exact mul_le_mul hha hhb hh.le ha.le
  have hd : (reducedH z:ℝ)^2/(2*(reducedA z:ℝ)*(reducedB z:ℝ)) ≤ 1/2 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2)).2
    nlinarith
  unfold correctionWeight
  exact ⟨mul_nonneg (mul_nonneg (mean_coeff_nonneg _) (mean_coeff_nonneg _)) (by positivity),
    by simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left hd (mul_nonneg (mean_coeff_nonneg _) (mean_coeff_nonneg _))⟩

private def meanMajor (z : ℕ×ℕ) : ℝ :=
    coeff z.1 * coeff z.2 * ((min (z.1+1) (z.2+1) : ℕ):ℝ)/16

private theorem meanMajor_sum : (∑' z : ℕ×ℕ, meanMajor z) = 1/32 := by
  unfold meanMajor
  rw [tsum_div_const]
  change (∑' z : ℕ×ℕ, SineSquareMinSum.coeff z.1 * SineSquareMinSum.coeff z.2 *
    ((min (z.1+1) (z.2+1) : ℕ):ℝ))/16 = _
  rw [SineSquareMinSum.exact_minsum]
  norm_num

private theorem meanMajor_summable : Summable meanMajor := by
  by_contra hn
  have h := tsum_eq_zero_of_not_summable hn
  rw [meanMajor_sum] at h
  norm_num at h

private theorem meanMajor_bound (z : ℕ×ℕ) :
    correctionWeight z * ((reducedH z:ℝ)/8) ≤ meanMajor z := by
  have hh : (0:ℝ) ≤ reducedH z := Nat.cast_nonneg _
  have hmin : (reducedH z:ℝ) ≤ ((min (z.1+1) (z.2+1):ℕ):ℝ) := by
    unfold reducedH reducedA reducedB
    exact_mod_cast min_le_min (Nat.div_le_self _ _) (Nat.div_le_self _ _)
  have hcoeff := mul_nonneg (mean_coeff_nonneg z.1) (mean_coeff_nonneg z.2)
  unfold meanMajor
  calc
    _ ≤ (coeff z.1 * coeff z.2/2)*((reducedH z:ℝ)/8) :=
      mul_le_mul_of_nonneg_right (mean_weight_bound z).2 (by positivity)
    _ ≤ (coeff z.1 * coeff z.2/2)*(((min (z.1+1) (z.2+1):ℕ):ℝ)/8) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmin (by norm_num)) (by positivity)
    _ = _ := by ring

private theorem centerWeight_summable (n : ℕ) :
    Summable (fun z : ℕ×ℕ => correctionWeight z * centeredFraction n (reducedH z)) := by
  apply (correctionWeight_summable.mul_right (1/2)).of_norm_bounded
  intro z
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mean_weight_bound z).1]
  exact mul_le_mul_of_nonneg_left (abs_centeredFraction_le n _ (mean_posH z)) (mean_weight_bound z).1

private theorem invHWeight_summable :
    Summable (fun z : ℕ×ℕ => correctionWeight z * (1/(2*(reducedH z:ℝ)))) := by
  apply (correctionWeight_summable.mul_right (1/2)).of_nonneg_of_le
  · intro z
    have hh : (0:ℝ) < reducedH z := by exact_mod_cast mean_posH z
    positivity [(mean_weight_bound z).1]
  · intro z
    apply mul_le_mul_of_nonneg_left _ (mean_weight_bound z).1
    have hhpositive : (0:ℝ) < reducedH z := by exact_mod_cast mean_posH z
    apply (div_le_div_iff₀ (by positivity : (0:ℝ) < 2*(reducedH z:ℝ)) (by norm_num : (0:ℝ)<2)).mpr
    have hh : (1:ℝ) ≤ reducedH z := by exact_mod_cast mean_posH z
    linarith

private theorem halfConstant_eq :
    (∑' z : ℕ×ℕ, correctionWeight z * (1/(2*(reducedH z:ℝ)))) =
      centeredSquareConstant/2 := by
  unfold centeredSquareConstant
  rw [← tsum_div_const]
  apply tsum_congr
  intro z
  have hh : (reducedH z:ℝ) ≠ 0 := by exact_mod_cast (mean_posH z).ne'
  unfold correctionWeight
  field_simp

/-- The averaged second-order oscillation has exact bias -C₂/2, with
a uniform unaveraged error at most 1/32. -/
theorem actual_oscillation_partial_sum_bounds (N : ℕ) :
    -(1:ℝ)/32 ≤ (∑ n ∈ range N, centeredSquareOscillation n)+(N:ℝ)*centeredSquareConstant/2 ∧
    (∑ n ∈ range N, centeredSquareOscillation n)+(N:ℝ)*centeredSquareConstant/2 ≤ 0 := by
  let f (n : ℕ) (z : ℕ×ℕ) :=
    correctionWeight z*(centeredFraction n (reducedH z)+1/(2*(reducedH z:ℝ)))
  have hfs (n : ℕ) : Summable (f n) := by
    simp only [f,mul_add]
    exact (centerWeight_summable n).add invHWeight_summable
  have hsum (n : ℕ) : (∑' z, f n z) = centeredSquareOscillation n + centeredSquareConstant/2 := by
    simp only [f,mul_add]
    rw [(centerWeight_summable n).tsum_add invHWeight_summable, halfConstant_eq,actual_oscillation_eq]
    rfl
  have hpot (z : ℕ×ℕ) :
      (∑ n ∈ range N, f n z) = correctionWeight z * residuePotential (reducedH z) N := by
    simp only [f]
    rw [← Finset.mul_sum, centeredFraction_sum _ _ (mean_posH z)]
  have he : (∑ n ∈ range N, centeredSquareOscillation n)+(N:ℝ)*centeredSquareConstant/2 =
      ∑' z : ℕ×ℕ, correctionWeight z * residuePotential (reducedH z) N := by
    calc
      _ = ∑ n ∈ range N, (centeredSquareOscillation n + centeredSquareConstant/2) := by
        rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
        ring
      _ = ∑ n ∈ range N, ∑' z, f n z := by simp_rw [hsum]
      _ = ∑' z, ∑ n ∈ range N, f n z := (Summable.tsum_finsetSum (fun n _ => hfs n)).symm
      _ = _ := tsum_congr hpot
  have hp (z : ℕ×ℕ) := residuePotential_range (reducedH z) N (mean_posH z)
  have hu (z : ℕ×ℕ) : correctionWeight z * residuePotential (reducedH z) N ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mean_weight_bound z).1 (hp z).2
  have hl (z : ℕ×ℕ) : - meanMajor z ≤ correctionWeight z * residuePotential (reducedH z) N := by
    have h := mul_le_mul_of_nonneg_left (hp z).1 (mean_weight_bound z).1
    have hm := meanMajor_bound z
    nlinarith
  have hs : Summable (fun z => correctionWeight z * residuePotential (reducedH z) N) := by
    apply meanMajor_summable.of_norm_bounded
    intro z
    rw [Real.norm_eq_abs,abs_of_nonpos (hu z)]
    linarith [hl z]
  rw [he]
  constructor
  · have h := Summable.tsum_le_tsum hl meanMajor_summable.neg hs
    rw [tsum_neg,meanMajor_sum] at h
    linarith
  · exact tsum_nonpos hu

#print axioms actual_oscillation_partial_sum_bounds
end SineSquareTail

namespace SineSquareTail
theorem actual_oscillation_cesaro_mean :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ range N, centeredSquareOscillation n)
      atTop (𝓝 (-centeredSquareConstant/2)) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  have hi : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have htop := hi.const_mul (1/32:ℝ)
  rw [mul_zero] at htop
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ htop
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have h := actual_oscillation_partial_sum_bounds N
  have he : (N:ℝ)⁻¹ * (∑ n ∈ range N, centeredSquareOscillation n) -
      (-centeredSquareConstant/2) =
      (N:ℝ)⁻¹ * ((∑ n ∈ range N, centeredSquareOscillation n)+(N:ℝ)*centeredSquareConstant/2) := by
    field_simp
    ring
  rw [he,abs_mul,abs_of_nonneg (inv_nonneg.mpr hNR.le),abs_of_nonpos h.2]
  calc
    _ ≤ (N:ℝ)⁻¹ * (1/32) := mul_le_mul_of_nonneg_left (by linarith [h.1]) (inv_nonneg.mpr hNR.le)
    _ = _ := by ring

theorem actual_second_residual_cesaro_mean :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ range N, actualSecondResidual n)
      atTop (𝓝 (-centeredSquareConstant/2)) := by
  have ht : Tendsto (fun n : ℕ => centeredSquareRemainderConstant/(n:ℝ)) atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ => ((n:ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv,mul_zero] using hi.const_mul centeredSquareRemainderConstant
  have hd : Tendsto (fun n : ℕ => actualSecondResidual n-centeredSquareOscillation n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ ht
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact actual_second_residual_bound n hn
  have hc := hd.cesaro.add actual_oscillation_cesaro_mean
  simpa only [sum_sub_distrib,mul_sub,sub_add_cancel,zero_add] using hc

#print axioms actual_oscillation_cesaro_mean
#print axioms actual_second_residual_cesaro_mean
end SineSquareTail
