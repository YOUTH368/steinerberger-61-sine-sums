/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFixedInterval
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
namespace NormalizedQuarticGap

/-- Enclose an exact signed rational with integer numerator and positive
denominator, using outward Euclidean division. -/
def FixedEnclosure.ofFraction (D n d : ℤ) : FixedEnclosure :=
  ⟨(D*n)/d,-((-(D*n))/d)⟩

def FixedEnclosure.scale (D : ℤ) (I : FixedEnclosure) (n d : ℤ) : FixedEnclosure :=
  I.mul D (FixedEnclosure.ofFraction D n d)

theorem fixedFraction_contains (D n d : ℤ) (hD : 0<D) (hd : 0<d) :
    (FixedEnclosure.ofFraction D n d).contains D ((n:ℝ)/(d:ℝ)) := by
  have hDR : (0:ℝ)<D := by exact_mod_cast hD
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have h1:=fixed_floor_bound (D*n) d hd
  have h2:=fixed_ceil_bound (D*n) d hd
  have he : ((D*n:ℤ):ℝ)/(d:ℝ)=(n:ℝ)/(d:ℝ)*(D:ℝ) := by push_cast; ring
  rw [he] at h1 h2
  unfold FixedEnclosure.contains FixedEnclosure.ofFraction
  exact ⟨(div_le_iff₀ hDR).2 h1,(le_div_iff₀ hDR).2 h2⟩

theorem fixedScale_contains (D n d : ℤ) (I : FixedEnclosure) (x : ℝ)
    (hD:0<D) (hd:0<d) (hx:I.contains D x) :
    (I.scale D n d).contains D (x*((n:ℝ)/(d:ℝ))) :=
  fixedMul_contains D hD I _ x _ hx (fixedFraction_contains D n d hD hd)

def FixedEnclosure.zero : FixedEnclosure := ⟨0,0⟩

theorem fixedZero_contains (D : ℤ) :
    FixedEnclosure.zero.contains D 0 := by
  simp [FixedEnclosure.zero,FixedEnclosure.contains]

/-- Interval widening by an outward integer error allowance. -/
def FixedEnclosure.widen (I : FixedEnclosure) (e : ℤ) : FixedEnclosure :=
  ⟨I.lo-e,I.hi+e⟩

theorem fixedWiden_contains (D e : ℤ) (I : FixedEnclosure) (x y : ℝ)
    (_hD:0<D) (hx:I.contains D x) (hxy:|y-x|≤(e:ℝ)/(D:ℝ)) :
    (I.widen e).contains D y := by
  rw [abs_le] at hxy
  unfold FixedEnclosure.contains FixedEnclosure.widen at *
  push_cast
  rw [sub_div,add_div]
  exact ⟨by linarith [hx.1,hxy.1],by linarith [hx.2,hxy.2]⟩

theorem fixedContains_abs (D : ℤ) (I : FixedEnclosure) (x : ℝ) (hD:0<D)
    (hx:I.contains D x) :
    |x| ≤ ((max I.lo.natAbs I.hi.natAbs : ℕ):ℝ)/(D:ℝ) := by
  have hDR:(0:ℝ)<D := by exact_mod_cast hD
  have h0:(I.lo:ℝ)≥-((I.lo.natAbs:ℕ):ℝ) := by
    have h : -I.lo ≤ ((Int.natAbs (-I.lo)):ℤ) := Int.le_natAbs
    rw [Int.natAbs_neg] at h
    have hh : -((I.lo.natAbs:ℕ):ℤ) ≤ I.lo := by omega
    exact_mod_cast hh
  have h1:(I.hi:ℝ)≤((I.hi.natAbs:ℕ):ℝ) := by
    by_cases hi : 0≤I.hi
    · have he : (I.hi.natAbs : ℤ)=I.hi := Int.natAbs_of_nonneg hi
      have heR := congrArg (fun t : ℤ => (t:ℝ)) he.symm
      exact le_of_eq (by simpa only [Int.cast_natCast] using heR)
    · exact (show (I.hi:ℝ)≤0 by exact_mod_cast le_of_not_ge hi).trans (by positivity)
  have hm0 : ((I.lo.natAbs:ℕ):ℝ)≤((max I.lo.natAbs I.hi.natAbs:ℕ):ℝ) := by exact_mod_cast le_max_left _ _
  have hm1 : ((I.hi.natAbs:ℕ):ℝ)≤((max I.lo.natAbs I.hi.natAbs:ℕ):ℝ) := by exact_mod_cast le_max_right _ _
  rw [abs_le]
  constructor
  · rw [←neg_div]
    exact (div_le_div_of_nonneg_right (by linarith : -((max I.lo.natAbs I.hi.natAbs:ℕ):ℝ)≤(I.lo:ℝ)) hDR.le).trans hx.1
  · exact hx.2.trans (div_le_div_of_nonneg_right (h1.trans hm1) hDR.le)

#print axioms fixedFraction_contains
#print axioms fixedScale_contains
#print axioms fixedWiden_contains
#print axioms fixedContains_abs
end NormalizedQuarticGap
