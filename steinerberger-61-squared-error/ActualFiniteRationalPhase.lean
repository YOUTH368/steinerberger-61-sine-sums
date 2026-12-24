/- SPDX-License-Identifier: MIT -/
import ActualNonresonantPhase
import OneModeActualScalarLimit
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology
namespace SineResonance
open SineSquareTail Stein61Rate SingleModeSuperquadratic

def modeMicroscopicProfile (Q h m : ℕ) (y : ℝ) : ℝ :=
  if (m*h)%Q=0 then cosTailErrorProfile ((m:ℝ)*y) else 0

def modeMicroscopicCorrection (Q h j m : ℕ) (y : ℝ) : ℝ :=
  if (m*h)%Q=0 then Real.cos (2*Real.pi*(m:ℝ)*y)/2 else
    Real.sin ((2*(j:ℝ)+1)*Real.pi*(((m*h)%Q:ℕ):ℝ)/(Q:ℝ)+2*Real.pi*(m:ℝ)*y)/
      (2*Real.sin (Real.pi*(((m*h)%Q:ℕ):ℝ)/(Q:ℝ)))

theorem mode_shift_mod (n Q h m : ℕ) (hQ : 0<Q) (z : ℝ) :
    cosTailError n ((m:ℝ)*((h:ℝ)/(Q:ℝ)+z))=
    cosTailError n ((((m*h)%Q:ℕ):ℝ)/(Q:ℝ)+(m:ℝ)*z) := by
  have he : (m:ℝ)*((h:ℝ)/(Q:ℝ)+z)=
      (((m*h)%Q:ℕ):ℝ)/(Q:ℝ)+(m:ℝ)*z+((m*h)/Q:ℕ) := by
    have hn := Nat.mod_add_div (m*h) Q
    have hr : (((m*h)%Q:ℕ):ℝ)+(Q:ℝ)*(((m*h)/Q:ℕ):ℝ)=(m:ℝ)*(h:ℝ) := by exact_mod_cast hn
    field_simp [show (Q:ℝ)≠0 by exact_mod_cast hQ.ne']
    linarith
  rw [he]
  simpa using (cosTailError_periodic_exact n).nat_mul (m*h/Q) ((((m*h)%Q:ℕ):ℝ)/(Q:ℝ)+(m:ℝ)*z)

theorem progression_tendsto (Q j : ℕ) (hQ : 0<Q) :
    Tendsto (fun k:ℕ=>Q*k+j) atTop atTop := by
  apply tendsto_atTop_mono (fun k=>?_ ) tendsto_id
  exact le_trans (by simpa using Nat.mul_le_mul_right k hQ) (Nat.le_add_right _ _)

/-- Exact first correction of each actual scalar tail at a rational microscopic
center, on a fixed progression. The resonance predicate is divisibility. -/
theorem actual_mode_first_correction (Q h j m : ℕ) (hQ : 0<Q) (hm : 0<m)
    (y : ℝ) (hy : y≠0) :
    Tendsto (fun k=>((Q*k+j:ℕ):ℝ)*(cosTailError (Q*k+j)
      ((m:ℝ)*((h:ℝ)/(Q:ℝ)+y/((Q*k+j:ℕ):ℝ)))-modeMicroscopicProfile Q h m y))
      atTop (𝓝 (modeMicroscopicCorrection Q h j m y)) := by
  let r := (m*h)%Q
  have hn := progression_tendsto Q j hQ
  have hmR : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  simp_rw [mode_shift_mod _ Q h m hQ]
  by_cases hr : r=0
  · unfold modeMicroscopicProfile modeMicroscopicCorrection
    simp only [show (m*h)%Q=0 from hr,if_true,Nat.cast_zero,zero_div,zero_add]
    have h := (actual_scalar_first_correction_limit ((m:ℝ)*y) (mul_ne_zero hmR hy)).comp hn
    simpa only [Function.comp_def,mul_assoc,←mul_div_assoc] using h
  · unfold modeMicroscopicProfile modeMicroscopicCorrection
    simp only [show (m*h)%Q≠0 from hr,if_false,sub_zero]
    have h := actual_nonresonant_rational_progression Q r j hQ (Nat.pos_of_ne_zero hr)
      (Nat.mod_lt _ hQ) ((m:ℝ)*y)
    simpa only [r,mul_div_assoc,mul_assoc] using h

/-- Arbitrary finite weighted Fourier-mode sum of the actual public scalar
tails: full first-order pointwise resonance formula, not a surrogate kernel. -/
theorem actual_finite_mode_first_correction (S : Finset ℕ) (b : ℕ→ℝ)
    (Q h j : ℕ) (hQ : 0<Q) (hm : ∀m∈S,0<m) (y : ℝ) (hy : y≠0) :
    Tendsto (fun k=>((Q*k+j:ℕ):ℝ)*((∑ m∈S,b m*cosTailError (Q*k+j)
        ((m:ℝ)*((h:ℝ)/(Q:ℝ)+y/((Q*k+j:ℕ):ℝ))))-
        ∑ m∈S,b m*modeMicroscopicProfile Q h m y)) atTop
      (𝓝 (∑ m∈S,b m*modeMicroscopicCorrection Q h j m y)) := by
  have ht (m : ℕ) (hm' : m∈S) :=
    (actual_mode_first_correction Q h j m hQ (hm m hm') y hy).const_mul (b m)
  have hh := tendsto_finsetSum S ht
  convert hh using 1
  funext k
  rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm'
  ring

#print axioms mode_shift_mod
#print axioms actual_mode_first_correction
#print axioms actual_finite_mode_first_correction
end SineResonance
