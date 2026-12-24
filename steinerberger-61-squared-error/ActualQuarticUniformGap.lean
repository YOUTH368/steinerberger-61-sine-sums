/- SPDX-License-Identifier: MIT -/
import ActualFiniteQuarticMassSigns
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
namespace SineResonance
open SineSquareTail Stein61Rate

/-- Explicit one-mode lower bound uniform over any additional nonnegative
modes. This strengthens strict positivity to the cutoff-uniform gap needed
for the original full positive Fourier series. -/
theorem finiteResProfile_cube_cos_ge_single (S : Finset ℕ) (b : ℕ→ℝ)
    (hS : ∀m∈S,0 < m) (hb : ∀m∈S,0 ≤ b m) (m : ℕ) (hm : m∈S) (ξ : ℝ) :
    b m^3*(∫ y,positiveProfile m y^3*Real.cos (2*Real.pi*ξ*y)) ≤
      ∫ y,finiteResProfile S b y^3*Real.cos (2*Real.pi*ξ*y) := by
  rw [finiteResProfile_fourier_cube_eq S b hS ξ]
  have h (i j k : ℕ) (hi : i∈S) (hj : j∈S) (hk : k∈S) :
      0 ≤ ∫ y,mixedWeightedTerm b i j k ξ y :=
    mixedWeightedTerm_integral_nonneg b i j k (hS i hi) (hS j hj) (hS k hk) (hb i hi) (hb j hj) (hb k hk) ξ
  have he : b m^3*(∫ y,positiveProfile m y^3*Real.cos (2*Real.pi*ξ*y)) =
      ∫ y,mixedWeightedTerm b m m m ξ y := by
    unfold mixedWeightedTerm
    rw [integral_const_mul]
    simp [pow_succ]
  rw [he]
  calc
    _≤∑ k∈S,∫ y,mixedWeightedTerm b m m k ξ y := single_le_sum (fun k hk=>h m m k hm hm hk) hm
    _≤∑ j∈S,∑ k∈S,∫ y,mixedWeightedTerm b m j k ξ y := single_le_sum (fun j hj=>sum_nonneg (fun k hk=>h m j k hm hj hk)) hm
    _≤_ := single_le_sum (fun i hi=>sum_nonneg (fun j hj=>sum_nonneg (fun k hk=>h i j k hi hj hk))) hm

theorem resonantMass_half_ge_single (S : Finset ℕ) (b : ℕ→ℝ) (Q h : ℕ)
    (hS : ∀m∈S,0 < m) (hb : ∀m∈S,0 ≤ b m) (m : ℕ) (hm : m∈resonantModes S Q h) :
    2*b m^4*(∫ y,positiveProfile m y^3*modeCos m y)≤resonantMass S b Q h/2 := by
  let R := resonantModes S Q h
  have hR (i : ℕ) (hi : i∈R) : 0 < i := hS i (Finset.mem_filter.mp hi).1
  have hbR (i : ℕ) (hi : i∈R) : 0 ≤ b i := hb i (Finset.mem_filter.mp hi).1
  have hJ (i : ℕ) : 0 ≤ ∫ y,finiteResProfile R b y^3*modeCos i y := by
    unfold modeCos
    rw [finiteResProfile_fourier_cube_eq R b hR]
    exact sum_nonneg fun j hj=>sum_nonneg fun k hk=>sum_nonneg fun l hl=>
      mixedWeightedTerm_integral_nonneg b j k l (hR j hj) (hR k hk) (hR l hl)
        (hbR j hj) (hbR k hk) (hbR l hl) i
  have hs : b m*(∫ y,finiteResProfile R b y^3*modeCos m y)≤
      ∑ i∈R,b i*(∫ y,finiteResProfile R b y^3*modeCos i y) :=
    single_le_sum (fun i hi=>mul_nonneg (hbR i hi) (hJ i)) hm
  have hl := finiteResProfile_cube_cos_ge_single R b hR hbR m hm m
  have hh := mul_le_mul_of_nonneg_left hl (hbR m hm)
  have hA := resonant_sum_eq_mass S b Q h hS
  change (∑ i∈R,b i*(∫ y,finiteResProfile R b y^3*modeCos i y))=resonantMass S b Q h/4 at hA
  rw [hA] at hs
  change b m*(b m^3*(∫ y,positiveProfile m y^3*modeCos m y))≤_ at hh
  nlinarith [hh.trans hs]

theorem nonresCorrection_ge_pair (S : Finset ℕ) (b : ℕ→ℝ) (Q h : ℕ)
    (hS : ∀m∈S,0 < m) (hb : ∀m∈S,0 ≤ b m)
    (m l : ℕ) (hm : m∈resonantModes S Q h) (hl : l∈nonresonantModes S Q h) :
    2*b l*b m^3*(∫ y,positiveProfile m y^3*modeCos l y)≤nonresCorrection S b Q h := by
  let R := resonantModes S Q h
  let N := nonresonantModes S Q h
  have hR (i : ℕ) (hi : i∈R) : 0 < i := hS i (Finset.mem_filter.mp hi).1
  have hbR (i : ℕ) (hi : i∈R) : 0 ≤ b i := hb i (Finset.mem_filter.mp hi).1
  have hJ (i : ℕ) : 0 ≤ ∫ y,finiteResProfile R b y^3*modeCos i y := by
    unfold modeCos
    rw [finiteResProfile_fourier_cube_eq R b hR]
    exact sum_nonneg fun j hj=>sum_nonneg fun k hk=>sum_nonneg fun l hl=>
      mixedWeightedTerm_integral_nonneg b j k l (hR j hj) (hR k hk) (hR l hl)
        (hbR j hj) (hbR k hk) (hbR l hl) i
  have hs : b l*(∫ y,finiteResProfile R b y^3*modeCos l y)≤
      ∑ i∈N,b i*(∫ y,finiteResProfile R b y^3*modeCos i y) :=
    single_le_sum (fun i hi=>mul_nonneg (hb i (Finset.mem_filter.mp hi).1) (hJ i)) hl
  have hlow := finiteResProfile_cube_cos_ge_single R b hR hbR m hm l
  have hh := mul_le_mul_of_nonneg_left hlow (hb l (Finset.mem_filter.mp hl).1)
  change b l*(b m^3*(∫ y,positiveProfile m y^3*modeCos l y))≤_ at hh
  unfold nonresCorrection
  nlinarith [hh.trans hs]

/-- Both raw correction contributions of the half-rational atom have fixed
strictly positive lower bounds, uniformly over all finite positive mode sets
including 1 and 2. This is precisely the even-p=4 residue gap witness. -/
theorem half_root_uniform_quartic_gap (S : Finset ℕ) (b : ℕ→ℝ)
    (hS : ∀m∈S,0 < m) (hb : ∀m∈S,0 ≤ b m)
    (h₁ : 1∈S) (h₂ : 2∈S) (hb₁ : 0 < b 1) (hb₂ : 0 < b 2) :
    0 < min (2*b 2^4*(∫ y,positiveProfile 2 y^3*modeCos 2 y))
          (2*b 1*b 2^3*(∫ y,positiveProfile 2 y^3*modeCos 1 y)) ∧
    min (2*b 2^4*(∫ y,positiveProfile 2 y^3*modeCos 2 y))
          (2*b 1*b 2^3*(∫ y,positiveProfile 2 y^3*modeCos 1 y)) ≤
      min (resonantMass S b 2 1/2) (nonresCorrection S b 2 1) := by
  have hm : 2∈resonantModes S 2 1 := by simp [resonantModes,h₂]
  have hl : 1∈nonresonantModes S 2 1 := by simp [nonresonantModes,h₁]
  constructor
  · apply lt_min
    · exact mul_pos (by positivity) (actual_profile_cube_cos_positive 2 (by norm_num) 2)
    · exact mul_pos (by positivity) (by simpa [positiveProfile,modeCos] using actual_profile_cube_cos_positive 2 (by norm_num) 1)
  · exact min_le_min (resonantMass_half_ge_single S b 2 1 hS hb 2 hm)
      (nonresCorrection_ge_pair S b 2 1 hS hb 2 1 hm hl)

#print axioms finiteResProfile_cube_cos_ge_single
#print axioms resonantMass_half_ge_single
#print axioms nonresCorrection_ge_pair
#print axioms half_root_uniform_quartic_gap
end SineResonance
