/- SPDX-License-Identifier: MIT -/
import SharpActualGroupedLocal
import SharpGroupedProfileBounds
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory Filter
open scoped Classical
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

def sharpRationalModes (M : Finset ℕ) (q : ℕ) : Finset ℕ :=
  M.filter (fun a=>q∣a)

def sharpRationalMass (M : Finset ℕ) (w : ℕ→ℝ) (q : ℕ) : ℝ :=
  ∑ a∈sharpRationalModes M q,w a

def sharpRationalLift (n : ℕ) (M : Finset ℕ) (w : ℕ→ℝ) (q : ℕ) (y : ℝ) : ℝ :=
  SharpGrouping.groupedFiniteTail (sharpRationalModes M q) (fun a : ℕ => (a:ℝ))
    w (cosTailError n) (n:ℝ) y

def sharpRationalLimit (M : Finset ℕ) (w : ℕ→ℝ) (q : ℕ) (y : ℝ) : ℝ :=
  SharpGrouping.groupedFiniteLimit (sharpRationalModes M q) (fun a : ℕ => (a:ℝ))
    w cosTailErrorProfile y

theorem sharpRationalLift_ae_actual (n : ℕ) (hn : 0<n) (M : Finset ℕ)
    (w : ℕ→ℝ) (r : RationalCyclePoint) (hM : ∀ a∈M,0<a) :
    ∀ᵐ y : ℝ ∂volume, |y|≤(n:ℝ)/2 →
      sharpGroupValue n M w (Int.fract (rationalCycleReal r)) (rationalCycleReal r+y/(n:ℝ))=
        sharpRationalLift n M w r.1.den y := by
  filter_upwards [sharpGroupValue_rational_scaled_local_ae n hn M w r hM] with y hy hbound
  rw [hy hbound]
  unfold sharpRationalLift SharpGrouping.groupedFiniteTail sharpRationalModes
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hres : r.1.den∣a
  · simp [hres]
  · simp [hres]

theorem sharpRationalLift_zero_exterior (n : ℕ) (M : Finset ℕ)
    (w : ℕ→ℝ) (q : ℕ) (hM : ∀ a∈M,0<a) (y : ℝ) (hy : (n:ℝ)/2< |y|) :
    sharpRationalLift n M w q y=0 := by
  unfold sharpRationalLift SharpGrouping.groupedFiniteTail
  apply Finset.sum_eq_zero
  intro a ha
  have hapos : 0<a := hM a (Finset.mem_filter.mp ha).1
  have haR : (1:ℝ)≤a := by exact_mod_cast hapos
  have hfar : (n:ℝ)/2< |(a:ℝ)*y| := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact hy.trans_le (le_mul_of_one_le_left (abs_nonneg _) haR)
  rw [if_neg (not_le.mpr hfar),mul_zero]

theorem sharpRationalLift_measurable (n : ℕ) (M : Finset ℕ) (w : ℕ→ℝ) (q : ℕ) :
    Measurable (sharpRationalLift n M w q) := by
  unfold sharpRationalLift SharpGrouping.groupedFiniteTail
  apply Finset.measurable_sum
  intro a _
  apply Measurable.const_mul
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (by unfold cosTailError Stein61.cosHarmonic;fun_prop) measurable_const

theorem sharpRationalLimit_measurable (M : Finset ℕ) (w : ℕ→ℝ) (q : ℕ) :
    Measurable (sharpRationalLimit M w q) := by
  unfold sharpRationalLimit SharpGrouping.groupedFiniteLimit
  apply Finset.measurable_sum
  intro a _
  apply Measurable.const_mul
  exact cosTailErrorProfile_measurable.comp (by fun_prop)

theorem sharpRationalMass_nonneg (M : Finset ℕ) (w : ℕ→ℝ) (q : ℕ)
    (hw : ∀ a∈M,0≤w a) : 0≤ sharpRationalMass M w q := by
  exact Finset.sum_nonneg (fun a ha=>hw a (Finset.mem_filter.mp ha).1)

#print axioms sharpRationalLift_ae_actual
#print axioms sharpRationalLift_zero_exterior
#print axioms sharpRationalLift_measurable
#print axioms sharpRationalLimit_measurable
end SineSquareTail
