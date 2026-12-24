/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
namespace NormalizedQuarticGap
/-- Integer scaled enclosure with outward rational rounding. -/
structure FixedEnclosure where
  lo : ℤ
  hi : ℤ
deriving Repr, DecidableEq

def FixedEnclosure.contains (D : ℤ) (I : FixedEnclosure) (x : ℝ) : Prop :=
  (I.lo:ℝ)/(D:ℝ)≤x ∧ x≤(I.hi:ℝ)/(D:ℝ)

def FixedEnclosure.add (I J : FixedEnclosure) : FixedEnclosure :=
  ⟨I.lo+J.lo,I.hi+J.hi⟩

def FixedEnclosure.neg (I : FixedEnclosure) : FixedEnclosure := ⟨-I.hi,-I.lo⟩

def FixedEnclosure.mul (D : ℤ) (I J : FixedEnclosure) : FixedEnclosure :=
  let z1 := I.lo*J.lo
  let z2 := I.lo*J.hi
  let z3 := I.hi*J.lo
  let z4 := I.hi*J.hi
  ⟨min (min z1 z2) (min z3 z4) / D,
   -((-max (max z1 z2) (max z3 z4)) / D)⟩

theorem fixedAdd_contains (D : ℤ) (I J : FixedEnclosure) (x y : ℝ)
    (hx : I.contains D x) (hy : J.contains D y) :
    (I.add J).contains D (x+y) := by
  unfold FixedEnclosure.contains FixedEnclosure.add at *
  push_cast
  rw [add_div,add_div]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem fixedNeg_contains (D : ℤ) (I : FixedEnclosure) (x : ℝ)
    (hx : I.contains D x) : I.neg.contains D (-x) := by
  unfold FixedEnclosure.contains FixedEnclosure.neg at *
  push_cast
  rw [neg_div,neg_div]
  exact ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

theorem fixed_floor_bound (z D : ℤ) (hD : 0<D) :
    ((z/D:ℤ):ℝ)≤(z:ℝ)/(D:ℝ) := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  apply (le_div_iff₀ hd).2
  exact_mod_cast (Int.ediv_mul_le z (ne_of_gt hD))

theorem fixed_ceil_bound (z D : ℤ) (hD : 0<D) :
    (z:ℝ)/(D:ℝ)≤((-((-z)/D):ℤ):ℝ) := by
  have h:=fixed_floor_bound (-z) D hD
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

theorem bilinear_box (a b c d x y : ℝ) (ha:a≤x) (hb:x≤b) (hc:c≤y) (hd:y≤d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d))≤x*y ∧
      x*y≤max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have h1 : min (a*c) (a*d)≤a*y ∧ a*y≤max (a*c) (a*d) := by
    by_cases h : 0≤a
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hc h),
       (mul_le_mul_of_nonneg_left hd h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hd (le_of_not_ge h)),
       (mul_le_mul_of_nonpos_left hc (le_of_not_ge h)).trans (le_max_left _ _)⟩
  have h2 : min (b*c) (b*d)≤b*y ∧ b*y≤max (b*c) (b*d) := by
    by_cases h : 0≤b
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hc h),
       (mul_le_mul_of_nonneg_left hd h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hd (le_of_not_ge h)),
       (mul_le_mul_of_nonpos_left hc (le_of_not_ge h)).trans (le_max_left _ _)⟩
  by_cases h : 0≤y
  · exact ⟨((min_le_left _ _).trans h1.1).trans (mul_le_mul_of_nonneg_right ha h),
      (mul_le_mul_of_nonneg_right hb h).trans (h2.2.trans (le_max_right _ _))⟩
  · exact ⟨((min_le_right _ _).trans h2.1).trans (mul_le_mul_of_nonpos_right hb (le_of_not_ge h)),
      (mul_le_mul_of_nonpos_right ha (le_of_not_ge h)).trans (h1.2.trans (le_max_left _ _))⟩

theorem fixedMul_contains (D : ℤ) (hD:0<D) (I J : FixedEnclosure) (x y : ℝ)
    (hx : I.contains D x) (hy : J.contains D y) :
    (I.mul D J).contains D (x*y) := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  rcases hx with ⟨hx0,hx1⟩
  rcases hy with ⟨hy0,hy1⟩
  have h := bilinear_box (I.lo:ℝ) (I.hi:ℝ) (J.lo:ℝ) (J.hi:ℝ)
    (x*(D:ℝ)) (y*(D:ℝ))
    ((div_le_iff₀ hd).1 hx0) ((le_div_iff₀ hd).1 hx1)
    ((div_le_iff₀ hd).1 hy0) ((le_div_iff₀ hd).1 hy1)
  let zlo := min (min (I.lo*J.lo) (I.lo*J.hi)) (min (I.hi*J.lo) (I.hi*J.hi))
  let zhi := max (max (I.lo*J.lo) (I.lo*J.hi)) (max (I.hi*J.lo) (I.hi*J.hi))
  have hlo : (zlo:ℝ) ≤ x*y*(D:ℝ)^2 := by
    unfold zlo
    push_cast
    convert h.1 using 1; ring
  have hhi : x*y*(D:ℝ)^2≤(zhi:ℝ) := by
    unfold zhi
    push_cast
    convert h.2 using 1; ring
  have hf := fixed_floor_bound zlo D hD
  have hc := fixed_ceil_bound zhi D hD
  change ((zlo/D:ℤ):ℝ)/(D:ℝ)≤x*y ∧ x*y≤((-((-zhi)/D):ℤ):ℝ)/(D:ℝ)
  constructor
  · apply (div_le_iff₀ hd).2
    refine hf.trans ?_
    exact (div_le_iff₀ hd).2 (by simpa only [pow_two,mul_assoc] using hlo)
  · apply (le_div_iff₀ hd).2
    refine le_trans ?_ hc
    exact (le_div_iff₀ hd).2 (by simpa only [pow_two,mul_assoc] using hhi)

#print axioms fixedAdd_contains
#print axioms fixedNeg_contains
#print axioms fixedMul_contains
end NormalizedQuarticGap
