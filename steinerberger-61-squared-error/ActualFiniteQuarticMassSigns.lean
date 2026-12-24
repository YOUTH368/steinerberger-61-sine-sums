/- SPDX-License-Identifier: MIT -/
import ActualQuarticCorrectionSigns
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace SineResonance
open SineSquareTail Stein61Rate

def resonantModes (S : Finset ℕ) (Q h : ℕ) := S.filter (fun m=>(m*h)%Q=0)
def nonresonantModes (S : Finset ℕ) (Q h : ℕ) := S.filter (fun m=>(m*h)%Q≠0)

def resonantMass (S : Finset ℕ) (b : ℕ→ℝ) (Q h : ℕ) :=
  ∫ y,finiteResProfile (resonantModes S Q h) b y^4

def nonresCorrection (S : Finset ℕ) (b : ℕ→ℝ) (Q h : ℕ) :=
  2* ∑ m∈nonresonantModes S Q h,b m*(∫ y,finiteResProfile (resonantModes S Q h) b y^3*modeCos m y)

def quarticLocalCorrection (S : Finset ℕ) (b : ℕ→ℝ) (Q h j : ℕ) :=
  ∫ y, 4*(∑ m∈S,b m*modeMicroscopicProfile Q h m y)^3 *
    (∑ m∈S,b m*modeMicroscopicCorrection Q h j m y)

theorem actual_microscopic_sum_eq (S : Finset ℕ) (b : ℕ→ℝ) (Q h : ℕ) (y : ℝ) :
    (∑ m∈S,b m*modeMicroscopicProfile Q h m y) =
    -finiteResProfile (resonantModes S Q h) b y := by
  unfold resonantModes finiteResProfile modeMicroscopicProfile
  rw [←Finset.sum_neg_distrib,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hr : (m*h)%Q=0
  · simp [hr]
  · simp [hr]

theorem finiteProfile_cube_modeCorrection_integrable (R : Finset ℕ) (b : ℕ→ℝ) (hR : ∀m∈R,0 < m)
    (Q h m : ℕ) (hQ : 0 < Q) (last : Bool) :
    Integrable (fun y=>finiteResProfile R b y^3*modeMicroscopicCorrection Q h (if last then Q-1 else 0) m y) := by
  let C := if (m*h)%Q=0 then 0 else Real.cos (modeAngle Q h m)/(2*Real.sin (modeAngle Q h m))
  let s : ℝ := if last && ((m*h)%Q≠0) then -1 else 1
  have he (y : ℝ) : modeMicroscopicCorrection Q h (if last then Q-1 else 0) m y =
      s*modeCos m y/2 + C*modeSin m y := by
    cases last
    · simpa [C,s] using modeCorrection_zero Q h m hQ y
    · by_cases hr : (m*h)%Q=0 <;> simpa [C,s,hr] using modeCorrection_last Q h m hQ y
  have hi₁ := finiteProfile_cube_bounded_integrable R b hR (modeCos m) (by unfold modeCos; fun_prop) 1 (fun _=>Real.abs_cos_le_one _)
  have hi₂ := finiteProfile_cube_bounded_integrable R b hR (modeSin m) (by unfold modeSin; fun_prop) 1 (fun _=>Real.abs_sin_le_one _)
  apply ((hi₁.const_mul (s/2)).add (hi₂.const_mul C)).congr
  filter_upwards with y
  rw [he]
  change s/2*(finiteResProfile R b y^3*modeCos m y)+C*(finiteResProfile R b y^3*modeSin m y)=_
  ring

theorem quarticLocalCorrection_eq_sum (S : Finset ℕ) (b : ℕ→ℝ) (Q h : ℕ) (hQ : 0 < Q)
    (hS : ∀m∈S,0 < m) (last : Bool) :
    quarticLocalCorrection S b Q h (if last then Q-1 else 0) =
      -2*∑ m∈S,(if last && ((m*h)%Q≠0) then -1 else 1)*b m*
        (∫ y,finiteResProfile (resonantModes S Q h) b y^3*modeCos m y) := by
  let R := resonantModes S Q h
  have hR (m : ℕ) (hm : m∈R) : 0 < m := hS m (Finset.mem_filter.mp hm).1
  unfold quarticLocalCorrection
  simp_rw [actual_microscopic_sum_eq]
  change (∫ y,4*(-finiteResProfile R b y)^3*(∑ m∈S,b m*modeMicroscopicCorrection Q h (if last then Q-1 else 0) m y))=_
  rw [show (fun y=>4*(-finiteResProfile R b y)^3*(∑ m∈S,b m*modeMicroscopicCorrection Q h (if last then Q-1 else 0) m y)) =
    (fun y=> -4*∑ m∈S,b m*(finiteResProfile R b y^3*modeMicroscopicCorrection Q h (if last then Q-1 else 0) m y)) by
      funext y
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      apply sum_congr rfl
      intro m hm
      ring]
  rw [integral_const_mul,integral_finsetSum S (fun m hm=>
    (finiteProfile_cube_modeCorrection_integrable R b hR Q h m hQ last).const_mul (b m))]
  simp_rw [integral_const_mul,finiteProfile_cube_modeCorrection_integral R b hR Q h _ hQ last]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro m hm
  ring

theorem resonant_sum_eq_mass (S : Finset ℕ) (b : ℕ→ℝ) (Q h : ℕ) (hS : ∀m∈S,0 < m) :
    (∑ m∈resonantModes S Q h,b m*(∫ y,finiteResProfile (resonantModes S Q h) b y^3*modeCos m y)) =
      resonantMass S b Q h/4 := by
  let R := resonantModes S Q h
  have hR (m : ℕ) (hm : m∈R) : 0 < m := hS m (Finset.mem_filter.mp hm).1
  unfold resonantMass
  change (∑ m∈R,b m*(∫ y,finiteResProfile R b y^3*modeCos m y))=_
  rw [←finiteResP4_mass_correction R b hR]
  unfold finiteResCos
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum R (fun m hm=>by
    have hi := (finiteProfile_cube_bounded_integrable R b hR (modeCos m) (by unfold modeCos; fun_prop) 1 (fun _=>Real.abs_cos_le_one _)).const_mul (b m)
    apply hi.congr
    filter_upwards with y
    unfold modeCos
    ring)]
  apply sum_congr rfl
  intro m hm
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold modeCos
  ring

theorem quarticLocalCorrection_signs (S : Finset ℕ) (b : ℕ→ℝ) (Q h : ℕ) (hQ : 0 < Q) (hS : ∀m∈S,0 < m) :
    quarticLocalCorrection S b Q h 0 = -resonantMass S b Q h/2 - nonresCorrection S b Q h ∧
    quarticLocalCorrection S b Q h (Q-1) = -resonantMass S b Q h/2 + nonresCorrection S b Q h := by
  have hr := resonant_sum_eq_mass S b Q h hS
  have h₀ := quarticLocalCorrection_eq_sum S b Q h hQ hS false
  have h₁ := quarticLocalCorrection_eq_sum S b Q h hQ hS true
  simp at h₀ h₁
  have hp := Finset.sum_filter_add_sum_filter_not S (fun m=>(m*h)%Q=0)
    (fun m=>b m*(∫ y,finiteResProfile (resonantModes S Q h) b y^3*modeCos m y))
  change (∑ m∈resonantModes S Q h,b m*(∫ y,finiteResProfile (resonantModes S Q h) b y^3*modeCos m y)) + (∑ m∈nonresonantModes S Q h,b m*(∫ y,finiteResProfile (resonantModes S Q h) b y^3*modeCos m y)) = _ at hp
  constructor
  · rw [h₀,←hp,hr]
    unfold nonresCorrection nonresonantModes
    ring
  · rw [h₁]
    have he : (∑ m∈S,if ((m*h)%Q=0) then b m*(∫ y,finiteResProfile (resonantModes S Q h) b y^3*modeCos m y) else -(b m*(∫ y,finiteResProfile (resonantModes S Q h) b y^3*modeCos m y))) =
        (∑ m∈resonantModes S Q h,b m*(∫ y,finiteResProfile (resonantModes S Q h) b y^3*modeCos m y)) -
        (∑ m∈nonresonantModes S Q h,b m*(∫ y,finiteResProfile (resonantModes S Q h) b y^3*modeCos m y)) := by
      unfold resonantModes nonresonantModes
      rw [Finset.sum_filter,Finset.sum_filter,←Finset.sum_sub_distrib]
      apply sum_congr rfl
      intro m hm
      by_cases hh : (m*h)%Q=0 <;> simp [hh]
    rw [he,resonant_sum_eq_mass S b Q h hS]
    unfold nonresCorrection
    ring

/-- Nonresonant term is strictly positive whenever each coefficient is
nonnegative and both the resonant and nonresonant sets contain a positive
coefficient. -/
theorem nonresCorrection_pos (S : Finset ℕ) (b : ℕ→ℝ) (Q h : ℕ)
    (hS : ∀m∈S,0 < m) (hb : ∀m∈S,0 ≤ b m)
    (hr : ∃m∈resonantModes S Q h,0 < b m) (hn : ∃m∈nonresonantModes S Q h,0 < b m) :
    0 < nonresCorrection S b Q h := by
  unfold nonresCorrection
  apply mul_pos (by norm_num)
  obtain ⟨m,hm,hbm⟩ := hn
  have hR (i : ℕ) (hi : i∈resonantModes S Q h) : 0 < i := hS i (Finset.mem_filter.mp hi).1
  have hbR (i : ℕ) (hi : i∈resonantModes S Q h) : 0 ≤ b i := hb i (Finset.mem_filter.mp hi).1
  have hJ (i : ℕ) : 0 < ∫ y,finiteResProfile (resonantModes S Q h) b y^3*modeCos i y :=
    actual_finite_res_profile_cube_cos_positive _ _ hR hbR hr i
  exact (mul_pos hbm (hJ m)).trans_le (single_le_sum (fun i hi=>mul_nonneg (hb i (Finset.mem_filter.mp hi).1) (hJ i).le) hm)

#print axioms quarticLocalCorrection_signs
#print axioms nonresCorrection_pos
end SineResonance
