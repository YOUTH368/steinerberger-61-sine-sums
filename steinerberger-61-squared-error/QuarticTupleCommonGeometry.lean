/- SPDX-License-Identifier: MIT -/
import QuarticLocalTupleIntegral
import SharpRationalCircleTransport
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory Filter intervalIntegral
open scoped BigOperators
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

def quartetGrid (a : ℕ) : Finset ℝ := (range a).image (fun j : ℕ=>(j:ℝ)/a)

def quartetCommonRoots (a : Fin 4→ℕ) : Finset ℝ :=
  (quartetGrid (a 0)).filter (fun r=>∀ i,r∈quartetGrid (a i))

theorem quartetCommonRoots_mem (a : Fin 4→ℕ) (r : ℝ) :
    r∈quartetCommonRoots a ↔ ∀ i,r∈quartetGrid (a i) := by
  unfold quartetCommonRoots
  simp only [mem_filter]
  exact ⟨fun h=>h.2,fun h=>⟨h 0,h⟩⟩

theorem quartetCommonRoots_card (a : Fin 4→ℕ) (i : Fin 4) :
    (quartetCommonRoots a).card≤a i := by
  calc
    _≤(quartetGrid (a i)).card := card_le_card (fun r hr=>(quartetCommonRoots_mem a r).mp hr i)
    _≤(range (a i)).card := card_image_le
    _=_ := card_range _

theorem quartetGrid_bounds (a : ℕ) (ha : 0<a) (r : ℝ) (hr : r∈quartetGrid a) :
    r∈Ico (0:ℝ) 1 ∧ (a:ℝ)*r∈Set.range (Int.cast : ℤ→ℝ) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
  have haR : 0<(a:ℝ) := by exact_mod_cast ha
  have hjR : (j:ℝ)<a := by exact_mod_cast mem_range.mp hj
  refine ⟨⟨by positivity,(div_lt_one haR).2 hjR⟩,?_⟩
  refine ⟨(j:ℤ),?_⟩
  push_cast
  field_simp

def quartetSelected (n a : ℕ) (r x : ℝ) : ℝ :=
  sharpGroupValue n {a} (fun _=>1) r x

theorem quartetSelected_eq (n a : ℕ) (r x : ℝ) :
    quartetSelected n a r x=if sharpNearestCycle a x=r then cosTailError n ((a:ℝ)*x) else 0 := by
  simp [quartetSelected,sharpGroupValue]

theorem quartetSelected_periodic (n a : ℕ) (ha : 0<a) (r : ℝ) :
    Function.Periodic (quartetSelected n a r) 1 :=
  sharpGroupValue_periodic n {a} (fun _=>1) r (by simpa using ha)

theorem quartetSelected_local_ae (n a : ℕ) (hn : 0<n) (ha : 0<a) (r : ℝ) (hr : r∈quartetGrid a) :
    ∀ᵐ y : ℝ ∂volume, |y|≤(n:ℝ)/2 →
      quartetSelected n a r (r+y/(n:ℝ))=quartetLift n a y := by
  obtain ⟨hri,hres⟩ := quartetGrid_bounds a ha r hr
  have h := sharpGroupValue_scaled_local_ae n hn {a} (fun _=>1) r (by simpa using ha)
  filter_upwards [h] with y hy hB
  unfold quartetSelected quartetLift
  have hh := hy hB
  rw [Int.fract_eq_self.mpr hri] at hh
  simpa [hres] using hh

theorem quartetLift_zero_exterior (n a : ℕ) (ha : 0<a) (y : ℝ) (hy : (n:ℝ)/2 < |y|) :
    quartetLift n a y=0 := by
  have haR : 1≤(a:ℝ) := by exact_mod_cast ha
  unfold quartetLift
  rw [if_neg (not_le_of_gt (hy.trans_le (by
    rw [abs_mul,abs_of_nonneg (show 0≤(a:ℝ) by positivity)]
    exact le_mul_of_one_le_left (abs_nonneg _) haR)))]

/-- Pointwise partition into the common-root contribution and the actual
noncommon tuple remainder. The root set has cardinal at most each mode. -/
theorem quartet_actual_partition (n : ℕ) (a : Fin 4→ℕ) (ha : ∀i,0<a i) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    (n:ℝ)*(∏ i,cosTailError n ((a i:ℝ)*x)) =
      actualQuarticTupleMix n a x+
      (n:ℝ)*∑ r∈quartetCommonRoots a,∏ i,quartetSelected n (a i) r x := by
  classical
  unfold actualQuarticTupleMix
  split
  · rename_i h
    have hz (r : ℝ) : (∏ i,quartetSelected n (a i) r x)=0 := by
      obtain ⟨i,j,hij⟩ := h
      have hn : ∃ k,sharpNearestCycle (a k) x≠r := by
        by_contra! hh
        exact hij ((hh i).trans (hh j).symm)
      obtain ⟨k,hk⟩ := hn
      apply prod_eq_zero (mem_univ k)
      rw [quartetSelected_eq,if_neg hk]
    simp [hz]
  · rename_i h
    have he (i : Fin 4) : sharpNearestCycle (a i) x=sharpNearestCycle (a 0) x := by
      by_contra hh
      exact h ⟨i,0,hh⟩
    let r := sharpNearestCycle (a 0) x
    have hr : r∈quartetCommonRoots a := (quartetCommonRoots_mem a r).2 fun i=>by
      change sharpNearestCycle (a 0) x∈quartetGrid (a i)
      rw [←he i]
      exact (show sharpNearestCycle (a i) x∈quartetGrid (a i) from by
        have hh := sharpNearestCycle_mem_groupRoots {a i} (a i) (ha i) (mem_singleton_self _) x hx
        obtain ⟨k,hk,hmem⟩ := mem_biUnion.mp hh
        rw [mem_singleton.mp hk] at hmem
        exact hmem)
    rw [sum_eq_single r]
    · simp [quartetSelected_eq,show ∀i,sharpNearestCycle (a i) x=r from he]
    · intro t ht hne
      apply prod_eq_zero (mem_univ (0:Fin 4))
      rw [quartetSelected_eq,if_neg (fun hh=>hne hh.symm)]
    · exact fun hh=>False.elim (hh hr)

#print axioms quartetCommonRoots_card
#print axioms quartetSelected_local_ae
#print axioms quartet_actual_partition
end SineSquareTail
