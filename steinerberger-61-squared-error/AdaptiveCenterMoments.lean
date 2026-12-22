/- SPDX-License-Identifier: MIT -/
import AdaptiveCenterIndex
import AdaptiveDHolder
set_option warningAsError true
noncomputable section
open Finset
namespace SineSquareTail
open SineGeneralP Stein61 Stein61Rate Stein61Fourier Stein61Global

theorem adaptiveCenterD_nonneg (M : ℕ) (r : RationalCyclePoint) :
    0≤adaptiveCenterD M r := by
  rw [adaptiveCenterD_eq_residue]
  exact adaptiveD_nonneg _ _ _ _ (fun _ => mul_nonneg (by positivity) (sineWeight_nonneg _))

/-- Exact finite center fiber comparison to complete coprime residues.
Any subset of rational centers of the same denominator is allowed. -/
theorem adaptiveCenterFiber_residue_bound (S : Finset RationalCyclePoint)
    (q M : ℕ) (hS : ∀ r∈S, r.1.den=q) (f : ℝ→ℝ)
    (hf : ∀ x,0≤x → 0≤f x) :
    (∑ r∈S,f (adaptiveCenterD M r)) ≤
      ∑ a∈(range q).filter (fun a => Nat.Coprime q a),
        f (adaptiveD q M a (fun m => 4/Real.pi*sineWeight (m-1))) := by
  classical
  let b := fun m : ℕ => 4/Real.pi*sineWeight (m-1)
  have hinj : Set.InjOn adaptiveNumerator (↑S : Set RationalCyclePoint) := by
    intro r hr s hs h
    exact adaptiveNumerator_injective_same_den r s ((hS r hr).trans (hS s hs).symm) h
  have hsub : S.image adaptiveNumerator⊆(range q).filter (fun a => Nat.Coprime q a) := by
    intro a ha
    obtain ⟨r,hr,hrA⟩ := Finset.mem_image.mp ha
    rw [← hrA]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simpa only [hS r hr] using adaptiveNumerator_lt r),
      by simpa only [hS r hr] using adaptiveNumerator_coprime r⟩
  calc
    _ = ∑ r∈S, f (adaptiveD q M (adaptiveNumerator r) b) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [adaptiveCenterD_eq_residue,hS r hr]
    _ = ∑ a∈S.image adaptiveNumerator, f (adaptiveD q M a b) := by
      rw [Finset.sum_image hinj]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
      hf _ (adaptiveD_nonneg _ _ _ _ (fun _ => mul_nonneg (by positivity) (sineWeight_nonneg _)))

theorem adaptiveCenterFiber_firstMoment (S : Finset RationalCyclePoint)
    (q M : ℕ) (hq : 0<q) (hS : ∀ r∈S, r.1.den=q) (p : ℝ) (hp : 1<p) :
    (∑ r∈S,adaptiveCenterD M r)≤
      (adaptiveMomentConst p)^(1/p)*(q:ℝ)^(2-1/p) := by
  exact (adaptiveCenterFiber_residue_bound S q M hS id (fun _ h => h)).trans
    (adaptiveD_actual_coeff_firstMoment q M hq p hp)

theorem adaptiveCenterFiber_pMoment (S : Finset RationalCyclePoint)
    (q M : ℕ) (hq : 0<q) (hS : ∀ r∈S, r.1.den=q) (p : ℝ) (hp : 1<p) :
    (∑ r∈S,(adaptiveCenterD M r)^p)≤adaptiveMomentConst p*(q:ℝ)^p := by
  have h := adaptiveCenterFiber_residue_bound S q M hS (fun x => x^p)
    (fun _ h => Real.rpow_nonneg h _)
  have hh := adaptiveD_actual_coeff_pMoment q M hq p hp
  exact (h.trans hh).trans_eq (by unfold adaptiveMomentConst; ring)

#print axioms adaptiveCenterFiber_residue_bound
#print axioms adaptiveCenterFiber_firstMoment
#print axioms adaptiveCenterFiber_pMoment
end SineSquareTail
