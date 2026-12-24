/- SPDX-License-Identifier: MIT -/
import ActualFiniteProfileFourierPositive
import ActualFiniteQuarticPhase
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology Interval
namespace SineResonance
open SineSquareTail Stein61Rate

theorem actualProfile_even (y : ℝ) :
    cosTailErrorProfile (-y)=cosTailErrorProfile y := by
  unfold cosTailErrorProfile rescaledCosDiff
  simp only [mul_neg,neg_neg,abs_neg]
  congr 2
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [neg_mul,Real.sin_neg,intervalIntegral.integral_neg]
  ring

theorem finiteResProfile_even (R : Finset ℕ) (b : ℕ→ℝ) (y : ℝ) :
    finiteResProfile R b (-y)=finiteResProfile R b y := by
  unfold finiteResProfile
  simp only [mul_neg,actualProfile_even]

def modeAngle (Q h m : ℕ) : ℝ := Real.pi*(((m*h)%Q:ℕ):ℝ)/(Q:ℝ)
def modeCos (m : ℕ) (y : ℝ) := Real.cos (2*Real.pi*(m:ℝ)*y)
def modeSin (m : ℕ) (y : ℝ) := Real.sin (2*Real.pi*(m:ℝ)*y)

theorem modeAngle_sin_pos (Q h m : ℕ) (hQ : 0<Q) (hr : (m*h)%Q≠0) :
    0<Real.sin (modeAngle Q h m) := by
  have hR : 0<(((m*h)%Q:ℕ):ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hQ' : 0<(Q:ℝ) := by exact_mod_cast hQ
  have hlt : (((m*h)%Q:ℕ):ℝ)<Q := by exact_mod_cast Nat.mod_lt (m*h) hQ
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold modeAngle
    positivity
  · unfold modeAngle
    exact (div_lt_iff₀ hQ').2 (mul_lt_mul_of_pos_left hlt Real.pi_pos)

theorem modeCorrection_zero (Q h m : ℕ) (hQ : 0<Q) (y : ℝ) :
    modeMicroscopicCorrection Q h 0 m y =
      modeCos m y/2 + (if (m*h)%Q=0 then 0 else Real.cos (modeAngle Q h m)/(2*Real.sin (modeAngle Q h m)))*modeSin m y := by
  unfold modeMicroscopicCorrection
  by_cases hr : (m*h)%Q=0
  · simp [hr,modeCos]
  · rw [if_neg hr,if_neg hr]
    have hs := modeAngle_sin_pos Q h m hQ hr
    unfold modeAngle at hs
    unfold modeAngle modeCos modeSin
    simp only [Nat.cast_zero, mul_zero,zero_add,one_mul,Real.sin_add]
    field_simp [hs.ne']

theorem modeCorrection_last (Q h m : ℕ) (hQ : 0<Q) (y : ℝ) :
    modeMicroscopicCorrection Q h (Q-1) m y =
      (if (m*h)%Q=0 then 1 else -1)*modeCos m y/2 +
      (if (m*h)%Q=0 then 0 else Real.cos (modeAngle Q h m)/(2*Real.sin (modeAngle Q h m)))*modeSin m y := by
  unfold modeMicroscopicCorrection
  by_cases hr : (m*h)%Q=0
  · simp [hr,modeCos]
  · rw [if_neg hr,if_neg hr,if_neg hr]
    have hs := modeAngle_sin_pos Q h m hQ hr
    have hQ' : (Q:ℝ)≠0 := by exact_mod_cast hQ.ne'
    have he : (2*((Q-1:ℕ):ℝ)+1)*Real.pi*(((m*h)%Q:ℕ):ℝ)/(Q:ℝ)+2*Real.pi*(m:ℝ)*y =
        -(modeAngle Q h m)+2*Real.pi*(m:ℝ)*y+(((m*h)%Q:ℕ):ℝ)*(2*Real.pi) := by
      rw [Nat.cast_sub (by omega : 1≤Q)]
      push_cast
      unfold modeAngle
      field_simp
      ring
    rw [he,Real.sin_add_nat_mul_two_pi,Real.sin_add,Real.sin_neg,Real.cos_neg]
    unfold modeCos modeSin
    change (-Real.sin (modeAngle Q h m)*Real.cos (2*Real.pi*(m:ℝ)*y)+Real.cos (modeAngle Q h m)*Real.sin (2*Real.pi*(m:ℝ)*y))/(2*Real.sin (modeAngle Q h m)) = -1*Real.cos (2*Real.pi*(m:ℝ)*y)/2+Real.cos (modeAngle Q h m)/(2*Real.sin (modeAngle Q h m))*Real.sin (2*Real.pi*(m:ℝ)*y)
    field_simp [hs.ne']

theorem finiteProfile_cube_bounded_integrable (R : Finset ℕ) (b : ℕ→ℝ) (hR : ∀m∈R,0<m)
    (g : ℝ→ℝ) (hg : Measurable g) (G : ℝ) (hG : ∀y,|g y|≤G) :
    Integrable (fun y=>finiteResProfile R b y^3*g y) := by
  apply ((finiteResProfile_power_integrable R b hR 3 (by norm_num)).const_mul G).mono'
  · have hmeas : Measurable (finiteResProfile R b) := by
      unfold finiteResProfile
      have h := cosTailErrorProfile_measurable
      fun_prop
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · apply Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    have h := mul_le_mul_of_nonneg_left (hG y) (by positivity : 0≤|finiteResProfile R b y|^3)
    rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast,mul_comm G]
    exact h

theorem finiteProfile_cube_sin_zero (R : Finset ℕ) (b : ℕ→ℝ) (m : ℕ) :
    (∫ y,finiteResProfile R b y^3*modeSin m y)=0 := by
  let f (y : ℝ) := finiteResProfile R b y^3*modeSin m y
  have he (y : ℝ) : f (-y)=-f y := by
    unfold f modeSin
    rw [finiteResProfile_even,mul_neg,Real.sin_neg,mul_neg]
  have hh := integral_neg_eq_self f volume
  simp_rw [he,integral_neg] at hh
  change (∫ y,f y)=0
  linarith

theorem finiteProfile_cube_modeCorrection_integral (R : Finset ℕ) (b : ℕ→ℝ) (hR : ∀m∈R,0<m)
    (Q h m : ℕ) (hQ : 0<Q) (last : Bool) :
    (∫ y,finiteResProfile R b y^3*modeMicroscopicCorrection Q h (if last then Q-1 else 0) m y) =
      (if last && ((m*h)%Q≠0) then -1 else 1)/2 * ∫ y,finiteResProfile R b y^3*modeCos m y := by
  let C := if (m*h)%Q=0 then 0 else Real.cos (modeAngle Q h m)/(2*Real.sin (modeAngle Q h m))
  let s : ℝ := if last && ((m*h)%Q≠0) then -1 else 1
  have he (y : ℝ) : modeMicroscopicCorrection Q h (if last then Q-1 else 0) m y =
      s*modeCos m y/2 + C*modeSin m y := by
    cases last
    · simpa [C,s] using modeCorrection_zero Q h m hQ y
    · by_cases hr : (m*h)%Q=0 <;> simpa [C,s,hr] using modeCorrection_last Q h m hQ y
  simp_rw [he,show ∀y,finiteResProfile R b y^3*(s*modeCos m y/2+C*modeSin m y)=
    s/2*(finiteResProfile R b y^3*modeCos m y)+C*(finiteResProfile R b y^3*modeSin m y) by intro y; ring]
  have hi₁ := finiteProfile_cube_bounded_integrable R b hR (modeCos m) (by unfold modeCos; fun_prop) 1
    (fun y=>Real.abs_cos_le_one _)
  have hi₂ := finiteProfile_cube_bounded_integrable R b hR (modeSin m) (by unfold modeSin; fun_prop) 1
    (fun y=>Real.abs_sin_le_one _)
  rw [integral_add (hi₁.const_mul _) (hi₂.const_mul _),integral_const_mul,integral_const_mul,finiteProfile_cube_sin_zero,mul_zero,add_zero]

#print axioms modeCorrection_zero
#print axioms modeCorrection_last
#print axioms finiteProfile_cube_modeCorrection_integral
end SineResonance
