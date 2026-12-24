/- SPDX-License-Identifier: MIT -/
import ActualMixedBandInverse
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace SineResonance
open SineSquareTail Stein61Rate

theorem actual_mixed_profile_cos_integrable (a₁ a₂ a₃ : ℕ) (h₁ : 0<a₁) (h₂ : 0<a₂) (h₃ : 0<a₃) (ξ : ℝ) :
    Integrable (fun y=>positiveProfile a₁ y*positiveProfile a₂ y*positiveProfile a₃ y*Real.cos (2*Real.pi*ξ*y)) := by
  apply ((localLpEnvelope_integrable 3 (by norm_num)).const_mul (8:ℝ)).mono'
  · unfold positiveProfile
    have hh := cosTailErrorProfile_measurable
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    have hL := (((mixed_profile_pointwise a₁ h₁ id tendsto_id y hy).mul
      (mixed_profile_pointwise a₂ h₂ id tendsto_id y hy)).mul
      (mixed_profile_pointwise a₃ h₃ id tendsto_id y hy)).mul_const (Real.cos (2*Real.pi*ξ*y))
    apply le_of_tendsto hL.norm
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact mixed_band_profile_dom a₁ a₂ a₃ n h₁ h₂ h₃ (by omega) y ξ hy

theorem finiteResProfile_eq_positive_sum (S : Finset ℕ) (b : ℕ→ℝ) (y : ℝ) :
    finiteResProfile S b y=∑ m∈S,b m*positiveProfile m y := by
  unfold finiteResProfile positiveProfile
  apply sum_congr rfl
  intro m hm
  ring

def mixedWeightedTerm (b : ℕ→ℝ) (i j k : ℕ) (ξ y : ℝ) : ℝ :=
  (b i*b j*b k)*(positiveProfile i y*positiveProfile j y*positiveProfile k y*Real.cos (2*Real.pi*ξ*y))

theorem mixedWeightedTerm_integrable (b : ℕ→ℝ) (i j k : ℕ)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (ξ : ℝ) :
    Integrable (mixedWeightedTerm b i j k ξ) :=
  (actual_mixed_profile_cos_integrable i j k hi hj hk ξ).const_mul _

theorem finiteResProfile_cube_expand (S : Finset ℕ) (b : ℕ→ℝ) (ξ y : ℝ) :
    finiteResProfile S b y^3*Real.cos (2*Real.pi*ξ*y)=
      ∑ i∈S,∑ j∈S,∑ k∈S,mixedWeightedTerm b i j k ξ y := by
  rw [finiteResProfile_eq_positive_sum,pow_succ,pow_succ,pow_one]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  unfold mixedWeightedTerm
  ring

theorem finiteResProfile_fourier_cube_eq (S : Finset ℕ) (b : ℕ→ℝ) (hS : ∀ m∈S,0 < m) (ξ : ℝ) :
    (∫ y,finiteResProfile S b y^3*Real.cos (2*Real.pi*ξ*y))=
      ∑ i∈S,∑ j∈S,∑ k∈S,(∫ y,mixedWeightedTerm b i j k ξ y) := by
  simp_rw [finiteResProfile_cube_expand]
  rw [integral_finsetSum S (fun i hi=>integrable_finsetSum S (fun j hj=>integrable_finsetSum S (fun k hk=>
    mixedWeightedTerm_integrable b i j k (hS i hi) (hS j hj) (hS k hk) ξ)))]
  apply sum_congr rfl
  intro i hi
  rw [integral_finsetSum S (fun j hj=>integrable_finsetSum S (fun k hk=>
    mixedWeightedTerm_integrable b i j k (hS i hi) (hS j hj) (hS k hk) ξ))]
  apply sum_congr rfl
  intro j hj
  rw [integral_finsetSum S (fun k hk=>mixedWeightedTerm_integrable b i j k (hS i hi) (hS j hj) (hS k hk) ξ)]

theorem mixedWeightedTerm_integral_nonneg (b : ℕ→ℝ) (i j k : ℕ) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hbi : 0≤b i) (hbj : 0≤b j) (hbk : 0≤b k) (ξ : ℝ) :
    0≤∫ y,mixedWeightedTerm b i j k ξ y := by
  unfold mixedWeightedTerm
  rw [integral_const_mul]
  exact mul_nonneg (mul_nonneg (mul_nonneg hbi hbj) hbk) (actual_mixed_profile_cos_positive i j k hi hj hk ξ).le

/-- Strict positivity of the cubic cosine coefficient for an arbitrary
finite nonnegative mixture of actual positive-tail dilations with at least
one nonzero coefficient. In particular all finite resonant groups at p=4. -/
theorem actual_finite_res_profile_cube_cos_positive (S : Finset ℕ) (b : ℕ→ℝ)
    (hS : ∀ m∈S,0 < m) (hb : ∀m∈S,0≤b m) (hpos : ∃ m∈S,0 < b m) (ξ : ℝ) :
    0<∫ y,finiteResProfile S b y^3*Real.cos (2*Real.pi*ξ*y) := by
  rw [finiteResProfile_fourier_cube_eq S b hS ξ]
  obtain ⟨m,hm,hmpos⟩ := hpos
  have h (i j k : ℕ) (hi : i∈S) (hj : j∈S) (hk : k∈S) :
      0≤∫ y,mixedWeightedTerm b i j k ξ y :=
    mixedWeightedTerm_integral_nonneg b i j k (hS i hi) (hS j hj) (hS k hk) (hb i hi) (hb j hj) (hb k hk) ξ
  have hm3 : 0<∫ y,mixedWeightedTerm b m m m ξ y := by
    unfold mixedWeightedTerm
    rw [integral_const_mul]
    exact mul_pos (mul_pos (mul_pos hmpos hmpos) hmpos) (actual_mixed_profile_cos_positive m m m (hS m hm) (hS m hm) (hS m hm) ξ)
  apply hm3.trans_le
  calc
    _≤∑ k∈S,∫ y,mixedWeightedTerm b m m k ξ y := single_le_sum (fun k hk=>h m m k hm hm hk) hm
    _≤∑ j∈S,∑ k∈S,∫ y,mixedWeightedTerm b m j k ξ y := single_le_sum (fun j hj=>sum_nonneg (fun k hk=>h m j k hm hj hk)) hm
    _≤_ := single_le_sum (fun i hi=>sum_nonneg (fun j hj=>sum_nonneg (fun k hk=>h i j k hi hj hk))) hm

#print axioms finiteResProfile_fourier_cube_eq
#print axioms actual_finite_res_profile_cube_cos_positive
end SineResonance
