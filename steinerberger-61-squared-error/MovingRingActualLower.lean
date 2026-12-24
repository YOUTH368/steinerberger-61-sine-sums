/- SPDX-License-Identifier: MIT -/
import MovingRingAtomsAbstractJoined
import MovingRingLowerTransferJoined
import GeneralLpAtomLimit
import GeneralPKernelTailPlus
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory Stein61 Stein61Rate Stein61Fourier Stein61AlmostEverywhere
open scoped ENNReal
namespace SineMovingRing
open SineSquareTail SineGeneralP

theorem movingRing_atom_mass_upper (p : ℝ) (hp : 1<p) :
    ∃ C : ℝ, 0≤C ∧ ∀ a : ℝ, 0<a →
      (∑' r : SineSquareTail.RationalCyclePoint,actualRationalTestMass p (movingRing a) r)≤a^2*C := by
  let D := ((2*Real.pi/9)*‖(cosTailErrorProfile_memLp p hp).toLp cosTailErrorProfile‖)^p
  have hD : 0≤D := by
    unfold D
    exact Real.rpow_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg) _
  let mass (r : RationalCyclePoint) := actualDenominatorMass p (r.1.den:ℝ)
  have hm0 (r : RationalCyclePoint) : 0 ≤ mass r := by
    unfold mass actualDenominatorMass
    exact powerMass_nonneg _ _
  have hm (r : RationalCyclePoint) : mass r≤D/(r.1.den:ℝ)^(2*p+1) := by
    have hq : 1≤(r.1.den:ℝ) := by exact_mod_cast Rat.den_pos r.1
    exact kernel_denominator_mass_upper hp.le hq _ (cosTailErrorProfile_memLp p hp)
  obtain ⟨C,hC,h⟩ := movingRing_atomic_quadratic p D hp hD mass hm0 hm
  refine ⟨C,hC,?_⟩
  intro a ha
  simpa only [actualRationalTestMass,rationalCycleReal,mass] using h a ha

/-- Direct moving-ring lower for the actual full centered-sine discrepancy.
No finite-prefix mixing or p-specific interface hypotheses are required. -/
theorem movingRing_actual_discrepancy_lower (p : ℝ) (hp : 1<p) :
    ∃ b c : ℝ, 0<b ∧ b≤1 ∧ 0<c ∧ ∃ N : ℕ, ∀ n≥N,
      c/(n:ℝ)≤ (n:ℝ)*(∫ x in (0:ℝ)..1,
        movingRing (b/n) x*|centeredSine n x-rateLimit x|^p)-
        ∑' r : SineSquareTail.RationalCyclePoint,actualRationalTestMass p (movingRing (b/n)) r := by
  obtain ⟨C,_,hC⟩ := movingRing_atom_mass_upper p hp
  exact movingRing_lower_of_target_quadratic p hp _ C hC

/-- The moving witnesses are valid bounded-Lipschitz tests after a factor 1/2. -/
theorem movingRing_half_test_bounds (a : ℝ) (ha : 0≤a) (ha1 : a≤1) :
    (∀ x,|movingRing a x/2|≤(1/4:ℝ)) ∧
    (∀ x y,|movingRing a x/2-movingRing a y/2|≤(1/2:ℝ)*|x-y|) ∧
    Function.Periodic (fun x=>movingRing a x/2) 1 := by
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [abs_div,abs_of_nonneg (movingRing_nonneg _ _),abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    linarith [movingRing_le a x ha]
  · intro x y
    rw [←sub_div,abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    linarith [movingRing_lip_one a x y]
  · intro x
    change movingRing a (x+1)/2=movingRing a x/2
    rw [movingRing_periodic a x]

/-- The actual, admissible moving witness, stated with its tested signed
discrepancy and exact sup-norm, Lipschitz, and periodicity certificates. -/
theorem movingRing_actual_BL_lower (p : ℝ) (hp : 1<p) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n≥N, ∃ ψ : ℝ→ℝ,
      (∀ x,|ψ x|≤(1/4:ℝ)) ∧
      (∀ x y,|ψ x-ψ y|≤(1/2:ℝ)*|x-y|) ∧ Function.Periodic ψ 1 ∧
      c/(n:ℝ)≤ (n:ℝ)*(∫ x in (0:ℝ)..1,
        ψ x*|centeredSine n x-rateLimit x|^p)-
        ∑' r : SineSquareTail.RationalCyclePoint,actualRationalTestMass p ψ r := by
  obtain ⟨b,c,hb,hb1,hc,N,hN⟩ := movingRing_actual_discrepancy_lower p hp
  refine ⟨c/2,by positivity,N+2,?_⟩
  intro n hn
  let a := b/(n:ℝ)
  have hn2 : 2≤n := by omega
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn2
  have hn0 : 0<(n:ℝ) := by positivity
  have ha : 0≤a := by positivity
  have ha1 : a≤1 := (div_le_iff₀ hn0).2 (by linarith)
  let ψ (x : ℝ) := movingRing a x/2
  obtain ⟨hB,hL,hP⟩ := movingRing_half_test_bounds a ha ha1
  refine ⟨ψ,hB,hL,hP,?_⟩
  have h := hN n (by omega)
  have hI : (∫ x in (0:ℝ)..1,ψ x*|centeredSine n x-rateLimit x|^p)=
      (1/2:ℝ)*(∫ x in (0:ℝ)..1,movingRing a x*|centeredSine n x-rateLimit x|^p) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    unfold ψ
    ring
  have hA : (∑' r : SineSquareTail.RationalCyclePoint,actualRationalTestMass p ψ r)=
      (1/2:ℝ)*(∑' r : SineSquareTail.RationalCyclePoint,actualRationalTestMass p (movingRing a) r) := by
    rw [←tsum_mul_left]
    apply tsum_congr
    intro r
    unfold actualRationalTestMass ψ
    ring
  rw [hI,hA]
  change c/(n:ℝ)≤(n:ℝ)*(∫ x in (0:ℝ)..1,movingRing a x*|centeredSine n x-rateLimit x|^p)-
      ∑' r : SineSquareTail.RationalCyclePoint,actualRationalTestMass p (movingRing a) r at h
  calc
    _=(1/2:ℝ)*(c/(n:ℝ)) := by ring
    _≤(1/2:ℝ)*((n:ℝ)*(∫ x in (0:ℝ)..1,movingRing a x*|centeredSine n x-rateLimit x|^p)-
      ∑' r : SineSquareTail.RationalCyclePoint,actualRationalTestMass p (movingRing a) r) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
    _=_ := by ring

#print axioms movingRing_actual_BL_lower
#print axioms movingRing_half_test_bounds
#print axioms movingRing_atom_mass_upper
#print axioms movingRing_actual_discrepancy_lower
end SineMovingRing
