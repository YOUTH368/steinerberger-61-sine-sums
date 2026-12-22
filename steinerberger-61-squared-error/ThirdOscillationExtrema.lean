/- SPDX-License-Identifier: MIT -/
import ActualThirdOrder
import OscillationExtrema
set_option warningAsError true
noncomputable section
open Filter Topology
namespace SineSquareTail
open SineSquareOscillation

def thirdMass : ℝ := ∑' z : ℕ×ℕ, correctionWeight z*(reducedH z:ℝ)

private theorem hpos (z : ℕ×ℕ) : 0 < reducedH z := by
  unfold reducedH reducedA reducedB
  have hg := Nat.gcd_pos_of_pos_left (z.2+1) (Nat.succ_pos z.1)
  exact lt_min (Nat.div_pos (Nat.gcd_le_left _ (Nat.succ_pos _)) hg)
    (Nat.div_pos (Nat.gcd_le_right _ (Nat.succ_pos _)) hg)

private theorem cpos (j : ℕ) : 0 < coeff j := by
  unfold coeff
  have hj := Nat.cast_nonneg (α := ℝ) j
  have hp := Real.pi_pos
  have hd : 0 < 4*((j:ℝ)+1)^2-1 := by nlinarith
  positivity

private theorem abpos (z : ℕ×ℕ) : 0 < reducedA z ∧ 0 < reducedB z := by
  unfold reducedA reducedB
  have hg := Nat.gcd_pos_of_pos_left (z.2+1) (Nat.succ_pos z.1)
  exact ⟨Nat.div_pos (Nat.gcd_le_left _ (Nat.succ_pos _)) hg,
    Nat.div_pos (Nat.gcd_le_right _ (Nat.succ_pos _)) hg⟩

private theorem wpos (z : ℕ×ℕ) : 0 < correctionWeight z := by
  have ha : (0:ℝ) < reducedA z := by exact_mod_cast (abpos z).1
  have hb : (0:ℝ) < reducedB z := by exact_mod_cast (abpos z).2
  have hh : (0:ℝ) < reducedH z := by exact_mod_cast hpos z
  unfold correctionWeight
  positivity [cpos z.1,cpos z.2]

private theorem massPos (z : ℕ×ℕ) : 0 < correctionWeight z*(reducedH z:ℝ) := by
  have hh : (0:ℝ) < reducedH z := by exact_mod_cast hpos z
  positivity [wpos z]

private theorem massSummable : Summable (fun z : ℕ×ℕ => correctionWeight z*(reducedH z:ℝ)) := by
  have hs := third_oscillation_summable 0
  have he (z : ℕ×ℕ) : correctionWeight z*(reducedH z:ℝ)*
      (centeredFraction 0 (reducedH z)^2-1/12) = correctionWeight z*(reducedH z:ℝ)*(1/6) := by
    rw [centeredFraction_eq_mod 0 _ (hpos z),Nat.zero_mod,Nat.cast_zero,zero_div,zero_sub]
    ring
  simp_rw [he] at hs
  have h := hs.mul_right (6:ℝ)
  apply h.congr
  intro z
  ring

private theorem bernBounds (n : ℕ) (z : ℕ×ℕ) :
    -(1:ℝ)/12 ≤ centeredFraction n (reducedH z)^2-1/12 ∧
    centeredFraction n (reducedH z)^2-1/12 ≤ 1/6 := by
  have hb := abs_le.mp (abs_centeredFraction_le n _ (hpos z))
  have hh := mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hb.2)
  constructor <;> nlinarith [sq_nonneg (centeredFraction n (reducedH z))]

theorem thirdOscillation_bounds (n : ℕ) :
    -thirdMass/12 ≤ thirdOscillation n ∧ thirdOscillation n ≤ thirdMass/6 := by
  unfold thirdMass thirdOscillation
  constructor
  · have h := Summable.tsum_le_tsum (fun z => mul_le_mul_of_nonneg_left
      (bernBounds n z).1 (massPos z).le) (massSummable.mul_right _) (third_oscillation_summable n)
    rw [massSummable.tsum_mul_right] at h
    linarith
  · have h := Summable.tsum_le_tsum (fun z => mul_le_mul_of_nonneg_left
      (bernBounds n z).2 (massPos z).le) (third_oscillation_summable n) (massSummable.mul_right _)
    rw [massSummable.tsum_mul_right] at h
    linarith

theorem thirdOscillation_factorial_limit :
    Tendsto (fun k : ℕ => thirdOscillation k.factorial) atTop (𝓝 (thirdMass/6)) := by
  have he : thirdMass/6 = ∑' z : ℕ×ℕ, correctionWeight z*(reducedH z:ℝ)*(1/6) := by
    rw [massSummable.tsum_mul_right]
    unfold thirdMass
    ring
  rw [he]
  unfold thirdOscillation
  apply tendsto_tsum_of_dominated_convergence
      (bound := fun z => correctionWeight z*(reducedH z:ℝ)*(1/6)) (massSummable.mul_right _)
  · intro z
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (reducedH z)] with k hk
    rw [centeredFraction_factorial _ _ (hpos z) hk]
    ring
  · exact Eventually.of_forall fun k z => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (massPos z).le]
      apply mul_le_mul_of_nonneg_left _ (massPos z).le
      have h := bernBounds k.factorial z
      exact abs_le.mpr ⟨by linarith [h.1],h.2⟩

def thirdSubLimit : ℝ :=
    ∑' z : ℕ×ℕ, correctionWeight z*(reducedH z:ℝ)*
      ((1/2-1/(reducedH z:ℝ))^2-1/12)

private theorem subBernBounds (z : ℕ×ℕ) :
    -(1:ℝ)/12 ≤ (1/2-1/(reducedH z:ℝ))^2-1/12 ∧
    (1/2-1/(reducedH z:ℝ))^2-1/12 ≤ 1/6 := by
  have hh : (1:ℝ) ≤ reducedH z := by exact_mod_cast hpos z
  have hi : 1/(reducedH z:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hh
  have hlo : (0:ℝ) ≤ 1/(reducedH z:ℝ) := by positivity
  constructor <;> nlinarith [sq_nonneg (1/2-1/(reducedH z:ℝ)),
    mul_nonneg hlo (sub_nonneg.mpr hi)]

theorem thirdOscillation_factorial_sub_one_limit :
    Tendsto (fun k : ℕ => thirdOscillation (k.factorial-1)) atTop (𝓝 thirdSubLimit) := by
  unfold thirdOscillation thirdSubLimit
  apply tendsto_tsum_of_dominated_convergence
      (bound := fun z => correctionWeight z*(reducedH z:ℝ)*(1/6)) (massSummable.mul_right _)
  · intro z
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (reducedH z)] with k hk
    rw [centeredFraction_factorial_sub_one _ _ (hpos z) hk]
  · exact Eventually.of_forall fun k z => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (massPos z).le]
      apply mul_le_mul_of_nonneg_left _ (massPos z).le
      have h := bernBounds (k.factorial-1) z
      exact abs_le.mpr ⟨by linarith [h.1],h.2⟩

theorem thirdSubLimit_lt_peak : thirdSubLimit < thirdMass/6 := by
  let f (z : ℕ×ℕ) := correctionWeight z*(reducedH z:ℝ)*((1/2-1/(reducedH z:ℝ))^2-1/12)
  let g (z : ℕ×ℕ) := correctionWeight z*(reducedH z:ℝ)*(1/6)
  have hf : Summable f := by
    apply (massSummable.mul_right (1/6)).of_norm_bounded
    intro z
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (massPos z).le]
    have h := subBernBounds z
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [h.1],h.2⟩) (massPos z).le
  have hg : Summable g := massSummable.mul_right _
  have hle (z : ℕ×ℕ) : f z ≤ g z := mul_le_mul_of_nonneg_left (subBernBounds z).2 (massPos z).le
  have hlt : f (1,2) < g (1,2) := by
    have h : reducedH (1,2)=2 := by decide
    dsimp [f,g]
    rw [h]
    have hp := massPos (1,2)
    rw [h] at hp
    norm_num
    nlinarith
  have hh := Summable.tsum_lt_tsum hle hlt hf hg
  change thirdSubLimit < ∑' z, g z at hh
  simpa only [g,massSummable.tsum_mul_right,thirdMass,div_eq_mul_inv,one_mul] using hh

/-- The actual scaled remainder after two terms has no ordinary
third-order constant, but a sharp upper subsequential limit. -/
theorem actual_third_scaled_no_limit :
    ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => actualThirdResidual n+thirdOscillation n)
      atTop (𝓝 L) := by
  rintro ⟨L,hL⟩
  have hD := hL.sub actualThirdResidual_tendsto_zero
  have he : (fun n : ℕ => actualThirdResidual n+thirdOscillation n-actualThirdResidual n) =
      thirdOscillation := by funext n; ring
  rw [he,sub_zero] at hD
  have e1 := tendsto_nhds_unique (hD.comp factorial_tendsto_atTop) thirdOscillation_factorial_limit
  have e2 := tendsto_nhds_unique (hD.comp factorial_sub_one_tendsto_atTop) thirdOscillation_factorial_sub_one_limit
  linarith [thirdSubLimit_lt_peak]

#print axioms thirdOscillation_bounds
#print axioms thirdOscillation_factorial_limit
#print axioms thirdOscillation_factorial_sub_one_limit
#print axioms thirdSubLimit_lt_peak
#print axioms actual_third_scaled_no_limit
end SineSquareTail

namespace SineSquareTail

theorem actual_third_scaled_limsup :
    limsup (fun n : ℕ => actualThirdResidual n+thirdOscillation n) atTop = thirdMass/6 := by
  let R (n : ℕ) := actualThirdResidual n+thirdOscillation n
  let U := thirdMass/6
  let L := -thirdMass/12
  have hUp : Tendsto (fun k : ℕ => R k.factorial) atTop (𝓝 U) := by
    have h := (actualThirdResidual_tendsto_zero.comp factorial_tendsto_atTop).add
      thirdOscillation_factorial_limit
    simpa only [R,Function.comp_def,zero_add,U] using h
  have hAbs : Tendsto (fun n : ℕ => |actualThirdResidual n|) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using (tendsto_zero_iff_norm_tendsto_zero.mp actualThirdResidual_tendsto_zero)
  have hbounds (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, L-ε ≤ R n ∧ R n ≤ U+ε := by
    filter_upwards [hAbs.eventually (gt_mem_nhds hε)] with n hn
    have hab := abs_lt.mp hn
    have h := thirdOscillation_bounds n
    dsimp [R,L,U]
    exact ⟨by linarith [h.1,hab.1],by linarith [h.2,hab.2]⟩
  have hBL : IsBoundedUnder (· ≥ ·) (atTop : Filter ℕ) R :=
    ⟨L-1,(hbounds 1 (by norm_num)).mono fun _ hn => hn.1⟩
  have hBU : IsBoundedUnder (· ≤ ·) (atTop : Filter ℕ) R :=
    ⟨U+1,(hbounds 1 (by norm_num)).mono fun _ hn => hn.2⟩
  change limsup R atTop = U
  apply le_antisymm
  · by_contra! hh
    let ε := (limsup R atTop-U)/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have he := limsup_le_of_le hBL.isCoboundedUnder_le
      ((hbounds ε hε).mono fun _ hn => hn.2)
    dsimp [ε] at he
    linarith
  · apply le_limsup_of_le hBU
    intro b hb
    exact le_of_tendsto hUp (factorial_tendsto_atTop.eventually hb)

#print axioms actual_third_scaled_limsup
end SineSquareTail
