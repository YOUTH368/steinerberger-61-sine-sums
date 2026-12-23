/- SPDX-License-Identifier: MIT -/
import ActualSubquadraticFiniteMixing
import SharpNearestRootLocal
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory Filter
open scoped Classical
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

/-- Actual nearest-root group evaluated in a circle lift around its root.
Only resonant modes inside their nearest half-cell remain. Their periodic
tail arguments reduce exactly to the scaled coordinate. -/
theorem sharpGroupValue_local (n : ℕ) (M : Finset ℕ) (w : ℕ→ℝ) (r z : ℝ)
    (hz : |z|≤1/2) (hM : ∀ a∈M,0<a)
    (htie : ∀ a∈M,circleGap ((a:ℝ)*(r+z))<1/2) :
    sharpGroupValue n M w (Int.fract r) (r+z)=
      ∑ a∈M,if ((a:ℝ)*r∈Set.range (Int.cast : ℤ→ℝ)) ∧ |(a:ℝ)*z|≤1/2
        then w a*cosTailError n ((a:ℝ)*z) else 0 := by
  classical
  unfold sharpGroupValue
  apply Finset.sum_congr rfl
  intro a ha
  have h := sharpNearestCycle_eq_root_iff a (hM a ha) r z hz (htie a ha)
  by_cases hc : ((a:ℝ)*r∈Set.range (Int.cast : ℤ→ℝ)) ∧ |(a:ℝ)*z|≤1/2
  · rw [if_pos (h.mpr hc),if_pos hc]
    obtain ⟨k,hk⟩ := hc.1
    rw [show (a:ℝ)*(r+z)=(a:ℝ)*z+(k:ℝ) by rw [hk];ring,cosTailError_add_int]
  · rw [if_neg (fun e => hc (h.mp e)),if_neg hc]

theorem sharpGroupValue_periodic (n : ℕ) (M : Finset ℕ) (w : ℕ→ℝ) (r : ℝ)
    (hM : ∀ a∈M,0<a) : Function.Periodic (sharpGroupValue n M w r) 1 := by
  intro x
  unfold sharpGroupValue
  apply Finset.sum_congr rfl
  intro a ha
  rw [sharpNearestCycle_periodic a (hM a ha) x]
  have ht : cosTailError n ((a:ℝ)*(x+1))=cosTailError n ((a:ℝ)*x) := by
    rw [show (a:ℝ)*(x+1)=(a:ℝ)*x+(a:ℝ) by ring]
    simpa using (cosTailError_periodic_exact n).nat_mul a ((a:ℝ)*x)
  rw [ht]

/-- Actual mode-root groups admit the local half-cell representation
almost everywhere in the scaled profile coordinate. -/
theorem sharpGroupValue_scaled_local_ae (n : ℕ) (hn : 0<n) (M : Finset ℕ)
    (w : ℕ→ℝ) (r : ℝ) (hM : ∀ a∈M,0<a) :
    ∀ᵐ y : ℝ ∂volume, |y|≤(n:ℝ)/2 →
      sharpGroupValue n M w (Int.fract r) (r+y/(n:ℝ))=
        ∑ a∈M,if ((a:ℝ)*r∈Set.range (Int.cast : ℤ→ℝ)) ∧ |(a:ℝ)*y|≤(n:ℝ)/2
          then w a*cosTailError n ((a:ℝ)*y/(n:ℝ)) else 0 := by
  classical
  have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hAE (a : ℕ) (ha : a∈M) :
      ∀ᵐ y : ℝ ∂volume,circleGap ((a:ℝ)*(r+y/(n:ℝ)))<1/2 := by
    have haR : 0<(a:ℝ) := Nat.cast_pos.mpr (hM a ha)
    have h := sharpAffine_gap_regular_ae ((a:ℝ)/(n:ℝ)) ((a:ℝ)*r) (div_ne_zero haR.ne' hnR.ne')
    filter_upwards [h] with y hy
    rw [show (a:ℝ)*(r+y/(n:ℝ))=(a:ℝ)/(n:ℝ)*y+(a:ℝ)*r by ring]
    exact hy.2
  have hAll : ∀ᵐ y : ℝ ∂volume,∀ a∈M,circleGap ((a:ℝ)*(r+y/(n:ℝ)))<1/2 :=
    (M.eventually_all.2 fun a ha => hAE a ha)
  filter_upwards [hAll] with y hy hbound
  have hz : |y/(n:ℝ)|≤1/2 := by rw [abs_div,abs_of_pos hnR];exact (div_le_iff₀ hnR).2 (by linarith)
  rw [sharpGroupValue_local n M w r _ hz hM hy]
  apply Finset.sum_congr rfl
  intro a ha
  rw [show (a:ℝ)*(y/(n:ℝ))=(a:ℝ)*y/(n:ℝ) by ring,abs_div,abs_of_pos hnR]
  have hh : |(a:ℝ)*y|/(n:ℝ)≤1/2 ↔ |(a:ℝ)*y|≤(n:ℝ)/2 := by
    rw [div_le_iff₀ hnR];constructor <;> intro h <;> linarith
  simp only [hh]

/-- Specialization to each exact rational denominator (circle representative
of the point 1 is 0, consistent with the periodic selector). -/
theorem sharpGroupValue_rational_scaled_local_ae (n : ℕ) (hn : 0<n) (M : Finset ℕ)
    (w : ℕ→ℝ) (r : RationalCyclePoint) (hM : ∀ a∈M,0<a) :
    ∀ᵐ y : ℝ ∂volume, |y|≤(n:ℝ)/2 →
      sharpGroupValue n M w (Int.fract (rationalCycleReal r))
        (rationalCycleReal r+y/(n:ℝ))=
        ∑ a∈M,if r.1.den∣a ∧ |(a:ℝ)*y|≤(n:ℝ)/2
          then w a*cosTailError n ((a:ℝ)*y/(n:ℝ)) else 0 := by
  classical
  filter_upwards [sharpGroupValue_scaled_local_ae n hn M w (rationalCycleReal r) hM] with y hy hbound
  rw [hy hbound]
  apply Finset.sum_congr rfl
  intro a ha
  have he : a-1+1=a := Nat.sub_add_cancel (hM a ha)
  have hc : ((a:ℝ)*rationalCycleReal r∈Set.range (Int.cast : ℤ→ℝ)) ↔ r.1.den∣a := by
    have h := modeResonant_rat_iff (a-1) r.1
    unfold modeResonant at h
    rw [he] at h
    have hcast : ((a-1:ℕ):ℝ)+1=(a:ℝ) := by exact_mod_cast he
    rw [hcast] at h
    exact h
  simp only [hc]

#print axioms sharpGroupValue_local
#print axioms sharpGroupValue_periodic
#print axioms sharpGroupValue_scaled_local_ae
#print axioms sharpGroupValue_rational_scaled_local_ae
end SineSquareTail
