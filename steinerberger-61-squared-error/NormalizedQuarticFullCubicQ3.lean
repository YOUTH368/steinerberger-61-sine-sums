/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticActualBoxQ3
import NormalizedQuarticFullWeight
import ActualFiniteModeLocalTransfer
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace NormalizedQuarticGap
open SineResonance NormalizedQuarticBox SineSquareTail Stein61Rate

def prefixModes (N : ℕ) : Finset ℕ := (Finset.range N).image fun k=>k+1

theorem prefixModes_mem (N k : ℕ) : k∈prefixModes N ↔ 0 < k ∧ k≤N := by
  unfold prefixModes
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have hi' := Finset.mem_range.1 hi
    omega
  · rintro ⟨h0,hN⟩
    exact ⟨k-1,Finset.mem_range.2 (by omega),by omega⟩

def fullResProfile (q : ℕ) (y : ℝ) : ℝ :=
  ∑' k : ℕ,fullResWeight q (k+1)*positiveProfile (k+1) y

theorem prefixResProfile_eq_sum (q N : ℕ) (y : ℝ) :
    finiteResProfile (prefixModes N) (fullResWeight q) y =
      ∑ k∈Finset.range N,fullResWeight q (k+1)*positiveProfile (k+1) y := by
  rw [finiteResProfile_eq_positive_sum]
  unfold prefixModes
  rw [Finset.sum_image (fun a _ b _ h=>Nat.add_right_cancel h)]

theorem prefixCoeffMass_le_one (q N : ℕ) (hq : 0 < q) :
    finiteModeCoeffMass (prefixModes N) (fullResWeight q)≤1 := by
  unfold finiteModeCoeffMass prefixModes
  rw [Finset.sum_image (fun a _ b _ h=>Nat.add_right_cancel h)]
  simp_rw [abs_of_nonneg (fullResWeight_nonneg q _ hq)]
  exact fullResWeight_prefix_le_one q N hq

theorem profile_dilated_cube_bound (k : ℕ) (hk : 0 < k) (y : ℝ) (hy : y≠0) :
    |positiveProfile k y|^(3:ℝ)≤localLpEnvelope 3 y := by
  unfold positiveProfile
  rw [abs_neg]
  exact profile_power_bound_dilated 3 y (by norm_num) hy k hk

theorem fullResProfile_summable (q : ℕ) (hq : 0 < q) (y : ℝ) (hy : y≠0) :
    Summable (fun k : ℕ=>fullResWeight q (k+1)*positiveProfile (k+1) y) := by
  let E := localLpEnvelope 3 y
  have hE : 0≤E := localLpEnvelope_nonneg _ _ (by norm_num)
  let R := E^(1/3:ℝ)
  have hR : 0≤R := Real.rpow_nonneg hE _
  have hpow : R^(3:ℝ)=E := by
    unfold R
    rw [←Real.rpow_mul hE]
    norm_num
  apply ((fullResWeight_summable q hq).mul_right R).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (fullResWeight_nonneg q _ hq)]
  apply mul_le_mul_of_nonneg_left _ (fullResWeight_nonneg q _ hq)
  apply (Real.rpow_le_rpow_iff (abs_nonneg _) hR (by norm_num : (0:ℝ)<3)).1
  rw [hpow]
  exact profile_dilated_cube_bound _ (by omega) y hy

theorem prefixResProfile_tendsto (q : ℕ) (hq : 0 < q) (y : ℝ) (hy : y≠0) :
    Tendsto (fun N=>finiteResProfile (prefixModes N) (fullResWeight q) y)
      atTop (𝓝 (fullResProfile q y)) := by
  simp_rw [prefixResProfile_eq_sum]
  exact (fullResProfile_summable q hq y hy).hasSum.tendsto_sum_nat

theorem prefixResProfile_cube_dom (q N : ℕ) (hq : 0 < q) (y ξ : ℝ) (hy : y≠0) :
    ‖finiteResProfile (prefixModes N) (fullResWeight q) y^3*Real.cos (2*Real.pi*ξ*y)‖≤
      localLpEnvelope 3 y := by
  have h := weighted_finset_power_bound (prefixModes N) (fullResWeight q)
    (fun k=>positiveProfile k y) 3 (localLpEnvelope 3 y) (by norm_num)
    (localLpEnvelope_nonneg _ _ (by norm_num)) (fun k hk=>
      profile_dilated_cube_bound k ((prefixModes_mem _ _).1 hk |>.1) y hy)
  rw [←finiteResProfile_eq_positive_sum] at h
  simp only [Real.rpow_ofNat] at h
  have hM := prefixCoeffMass_le_one q N hq
  have hM0 := finiteModeCoeffMass_nonneg (prefixModes N) (fullResWeight q)
  have hM3 : finiteModeCoeffMass (prefixModes N) (fullResWeight q)^3≤1 :=
    (pow_le_pow_left₀ hM0 hM 3).trans_eq (by norm_num)
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (Real.abs_cos_le_one _)).trans
    (h.trans (mul_le_of_le_one_left (localLpEnvelope_nonneg _ _ (by norm_num)) hM3))

theorem fullResCube_tendsto (q : ℕ) (hq : 0 < q) (ξ : ℝ) :
    Tendsto (fun N=>∫ y,finiteResProfile (prefixModes N) (fullResWeight q) y^3*Real.cos (2*Real.pi*ξ*y))
      atTop (𝓝 (∫ y,fullResProfile q y^3*Real.cos (2*Real.pi*ξ*y))) := by
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (localLpEnvelope 3)
  · apply Eventually.of_forall
    intro N
    simp_rw [finiteResProfile_eq_positive_sum,positiveProfile]
    have hh := cosTailErrorProfile_measurable
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · apply Eventually.of_forall
    intro N
    filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    exact prefixResProfile_cube_dom q N hq y ξ hy
  · exact localLpEnvelope_integrable 3 (by norm_num)
  · filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    exact ((prefixResProfile_tendsto q hq y hy).pow 3).mul_const _

theorem fullResCube_nonneg (q : ℕ) (hq : 0 < q) (ξ : ℝ) :
    0≤∫ y,fullResProfile q y^3*Real.cos (2*Real.pi*ξ*y) := by
  apply ge_of_tendsto (fullResCube_tendsto q hq ξ)
  apply Eventually.of_forall
  intro N
  rw [finiteResProfile_fourier_cube_eq _ _ (fun k hk=>(prefixModes_mem _ _).1 hk |>.1)]
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  apply Finset.sum_nonneg
  intro k hk
  exact mixedWeightedTerm_integral_nonneg _ _ _ _ ((prefixModes_mem _ _).1 hi |>.1)
    ((prefixModes_mem _ _).1 hj |>.1) ((prefixModes_mem _ _).1 hk |>.1)
    (fullResWeight_nonneg _ _ hq) (fullResWeight_nonneg _ _ hq) (fullResWeight_nonneg _ _ hq) ξ

theorem fullResCube_q3_lower (m : ℤ) (hm : m=1∨m=2) :
    (1/3:ℝ)≤∫ y,fullResProfile 3 y^3*Real.cos (2*Real.pi*((m:ℝ)/3)*y) := by
  apply ge_of_tendsto (fullResCube_tendsto 3 (by decide) ((m:ℝ)/3))
  filter_upwards [eventually_ge_atTop (130:ℕ)] with N hN
  exact (actual_finite_q3_cubic_lower m hm (prefixModes N) (fullResWeight 3)
    (fun k hk=>(prefixModes_mem _ _).1 hk |>.1) (fun k _=>fullResWeight_nonneg _ _ (by decide))
    (fun k hk hkN=>(prefixModes_mem _ _).2 ⟨hk,hkN.trans hN⟩)
    (fun k _ hk=>fullResWeight_q3_floor k hk)).le

#print axioms fullResCube_tendsto
#print axioms fullResCube_nonneg
#print axioms fullResCube_q3_lower
end NormalizedQuarticGap
