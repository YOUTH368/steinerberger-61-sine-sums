/- SPDX-License-Identifier: MIT -/
import ActualOscillation
import OscillationExtrema
set_option warningAsError true
noncomputable section
open Filter Topology
namespace SineSquareTail
open SineSquareOscillation

private theorem correctionWeight_nonnegative (z : ℕ × ℕ) : 0 ≤ correctionWeight z := by
  have hc (j : ℕ) : 0 ≤ coeff j := by
    unfold coeff
    have hp := Real.pi_pos
    have hj := Nat.cast_nonneg (α := ℝ) j
    have hd : 0 < 4*((j:ℝ)+1)^2-1 := by nlinarith
    positivity
  unfold correctionWeight
  exact mul_nonneg (mul_nonneg (hc _) (hc _)) (div_nonneg (sq_nonneg _) (by positivity))

private theorem reducedH_positive (z : ℕ × ℕ) : 0 < reducedH z := by
  unfold reducedH reducedA reducedB
  have hg := Nat.gcd_pos_of_pos_left (z.2+1) (Nat.succ_pos z.1)
  exact lt_min (Nat.div_pos (Nat.gcd_le_left _ (Nat.succ_pos z.1)) hg)
    (Nat.div_pos (Nat.gcd_le_right _ (Nat.succ_pos z.2)) hg)

theorem actual_second_residual_diff_tendsto :
    Tendsto (fun n : ℕ => actualSecondResidual n-centeredSquareOscillation n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => centeredSquareRemainderConstant/(n:ℝ)) atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ => ((n:ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv, mul_zero] using hi.const_mul centeredSquareRemainderConstant
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ ht
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact actual_second_residual_bound n hn

theorem actual_second_residual_liminf_limsup :
    liminf actualSecondResidual atTop = lowerLimit correctionWeight ∧
    limsup actualSecondResidual atTop = upperLimit correctionWeight reducedH := by
  let D := centeredSquareOscillation
  let R := actualSecondResidual
  let L := lowerLimit correctionWeight
  let U := upperLimit correctionWeight reducedH
  have hfun : D = coefficient correctionWeight reducedH := funext actual_oscillation_eq
  have hD (n : ℕ) : L ≤ D n ∧ D n ≤ U := by
    rw [hfun]
    exact coefficient_exact_bounds correctionWeight reducedH correctionWeight_summable
      correctionWeight_nonnegative reducedH_positive n
  have hLow : Tendsto (fun k : ℕ => D k.factorial) atTop (𝓝 L) := by
    rw [hfun]
    exact coefficient_factorial_limit correctionWeight reducedH correctionWeight_summable
      correctionWeight_nonnegative reducedH_positive
  have hUp : Tendsto (fun k : ℕ => D (k.factorial-1)) atTop (𝓝 U) := by
    rw [hfun]
    exact coefficient_factorial_sub_one_limit correctionWeight reducedH correctionWeight_summable
      correctionWeight_nonnegative reducedH_positive
  have hdiff : Tendsto (fun n : ℕ => R n-D n) atTop (𝓝 0) := actual_second_residual_diff_tendsto
  have hLowR : Tendsto (fun k : ℕ => R k.factorial) atTop (𝓝 L) := by
    have he := (hdiff.comp factorial_tendsto_atTop).add hLow
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using he
  have hUpR : Tendsto (fun k : ℕ => R (k.factorial-1)) atTop (𝓝 U) := by
    have he := (hdiff.comp factorial_sub_one_tendsto_atTop).add hUp
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using he
  have hdiff' : Tendsto (fun n : ℕ => |R n-D n|) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using (tendsto_zero_iff_norm_tendsto_zero.mp hdiff)
  have hbounds (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, L-ε ≤ R n ∧ R n ≤ U+ε := by
    filter_upwards [hdiff'.eventually (gt_mem_nhds hε)] with n hn
    have hab := abs_lt.mp hn
    exact ⟨by linarith [(hD n).1,hab.1], by linarith [(hD n).2,hab.2]⟩
  have hBL : IsBoundedUnder (· ≥ ·) (atTop : Filter ℕ) R :=
    ⟨L-1,(hbounds 1 (by norm_num)).mono (fun _ hn => hn.1)⟩
  have hBU : IsBoundedUnder (· ≤ ·) (atTop : Filter ℕ) R :=
    ⟨U+1,(hbounds 1 (by norm_num)).mono (fun _ hn => hn.2)⟩
  change liminf R atTop = L ∧ limsup R atTop = U
  constructor
  · apply le_antisymm
    · apply liminf_le_of_le hBL
      intro b hb
      exact ge_of_tendsto hLowR (factorial_tendsto_atTop.eventually hb)
    · by_contra! hh
      let ε := (L-liminf R atTop)/2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have he := le_liminf_of_le hBU.isCoboundedUnder_ge
        ((hbounds ε hε).mono (fun _ hn => hn.1))
      dsimp [ε] at he
      linarith
  · apply le_antisymm
    · by_contra! hh
      let ε := (limsup R atTop-U)/2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have he := limsup_le_of_le hBL.isCoboundedUnder_le
        ((hbounds ε hε).mono (fun _ hn => hn.2))
      dsimp [ε] at he
      linarith
    · apply le_limsup_of_le hBU
      intro b hb
      exact le_of_tendsto hUpR (factorial_sub_one_tendsto_atTop.eventually hb)

#print axioms actual_second_residual_diff_tendsto
#print axioms actual_second_residual_liminf_limsup
end SineSquareTail
