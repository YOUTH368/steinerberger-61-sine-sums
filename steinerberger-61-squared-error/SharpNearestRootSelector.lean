/- SPDX-License-Identifier: MIT -/
import SharpPairPointwise
import Mathlib.MeasureTheory.Function.Floor
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

/-- Deterministic nearest integer, choosing the lower one at midpoint ties. -/
def sharpNearestInt (x : ℝ) : ℤ :=
  if Int.fract x≤1-Int.fract x then ⌊x⌋ else ⌊x⌋+1

theorem sharpNearestInt_distance (x : ℝ) :
    circleGap x=|x-(sharpNearestInt x:ℝ)| := by
  unfold circleGap sharpNearestInt
  by_cases h : Int.fract x≤1-Int.fract x
  · rw [if_pos h,min_eq_left h,Int.fract,abs_of_nonneg]
    exact sub_nonneg.mpr (Int.floor_le x)
  · rw [if_neg h,min_eq_right (le_of_not_ge h),Int.fract]
    push_cast
    rw [abs_of_nonpos (by linarith [Int.lt_floor_add_one x])]
    ring

theorem sharpNearestInt_add_int (x : ℝ) (k : ℤ) :
    sharpNearestInt (x+k)=sharpNearestInt x+k := by
  unfold sharpNearestInt
  rw [Int.fract_add_intCast,Int.floor_add_intCast]
  split_ifs <;> omega

theorem sharpNearestInt_measurable : Measurable sharpNearestInt := by
  unfold sharpNearestInt
  exact Measurable.ite (measurableSet_le measurable_fract (measurable_const.sub measurable_fract))
    Int.measurable_floor (Int.measurable_floor.add_const _)

/-- Lift to the closest grid point on the real line, then take its
circle representative in [0,1). -/
def sharpNearestLift (a : ℕ) (x : ℝ) : ℝ :=
  (sharpNearestInt ((a:ℝ)*x):ℝ)/(a:ℝ)

def sharpNearestCycle (a : ℕ) (x : ℝ) : ℝ :=
  Int.fract (sharpNearestLift a x)

theorem sharpNearestLift_measurable (a : ℕ) : Measurable (sharpNearestLift a) := by
  unfold sharpNearestLift
  have h : Measurable (fun x : ℝ => sharpNearestInt ((a:ℝ)*x)) :=
    sharpNearestInt_measurable.comp (measurable_const.mul measurable_id)
  exact ((measurable_of_countable (Int.cast : ℤ→ℝ)).comp h).div_const _

theorem sharpNearestCycle_measurable (a : ℕ) : Measurable (sharpNearestCycle a) :=
  (sharpNearestLift_measurable a).fract

theorem sharpNearestLift_distance (a : ℕ) (ha : 0<a) (x : ℝ) :
    |x-sharpNearestLift a x|=circleGap ((a:ℝ)*x)/(a:ℝ) := by
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  rw [sharpNearestLift,sharpNearestInt_distance]
  rw [show x-(sharpNearestInt ((a:ℝ)*x):ℝ)/(a:ℝ) =
    ((a:ℝ)*x-(sharpNearestInt ((a:ℝ)*x):ℝ))/(a:ℝ) by field_simp [haR.ne'],
    abs_div,abs_of_pos haR]

theorem sharpNearestLift_add_one (a : ℕ) (ha : 0<a) (x : ℝ) :
    sharpNearestLift a (x+1)=sharpNearestLift a x+1 := by
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  unfold sharpNearestLift
  rw [show (a:ℝ)*(x+1)=(a:ℝ)*x+((a:ℤ):ℝ) by push_cast;ring,sharpNearestInt_add_int]
  push_cast
  rw [add_div,div_self haR.ne']

theorem sharpNearestCycle_periodic (a : ℕ) (ha : 0<a) :
    Function.Periodic (sharpNearestCycle a) 1 := by
  intro x
  unfold sharpNearestCycle
  rw [sharpNearestLift_add_one a ha]
  simpa only [Int.cast_one] using Int.fract_add_intCast (sharpNearestLift a x) 1

theorem sharpNearestLift_unit_numerator (a : ℕ) (ha : 0<a) (x : ℝ)
    (hx : x∈Icc (0:ℝ) 1) :
    ∃ j : ℕ,j≤a ∧ sharpNearestLift a x=(j:ℝ)/(a:ℝ) ∧
      |x-(j:ℝ)/(a:ℝ)|=circleGap ((a:ℝ)*x)/(a:ℝ) := by
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  let k := sharpNearestInt ((a:ℝ)*x)
  have hg := (circleGap_bounds ((a:ℝ)*x)).2
  rw [sharpNearestInt_distance,abs_le] at hg
  change -(1/2:ℝ)≤(a:ℝ)*x-(k:ℝ) ∧ (a:ℝ)*x-(k:ℝ)≤1/2 at hg
  have h0 : 0≤(a:ℝ)*x := mul_nonneg haR.le hx.1
  have h1 : (a:ℝ)*x≤(a:ℝ) := by nlinarith [hx.2]
  have hk0 : 0≤k := by
    by_contra! h
    have h' : (k:ℝ)≤ -1 := by exact_mod_cast (show k≤-1 by omega)
    linarith [hg.2]
  have hkA : k≤(a:ℤ) := by
    by_contra! h
    have h' : (a:ℝ)+1≤(k:ℝ) := by exact_mod_cast (show (a:ℤ)+1≤k by omega)
    linarith [hg.1]
  obtain ⟨j,hj⟩ := Int.eq_ofNat_of_zero_le hk0
  have hjle : j≤a := by rw [hj] at hkA;exact_mod_cast hkA
  have hlift : sharpNearestLift a x=(j:ℝ)/(a:ℝ) := by
    change (k:ℝ)/(a:ℝ)=_
    rw [hj]
    push_cast; rfl
  exact ⟨j,hjle,hlift,by rw [←hlift];exact sharpNearestLift_distance a ha x⟩

theorem sharpNearestCycle_eq_zero_of_endpoint (a j : ℕ) (ha : 0<a) (x : ℝ)
    (hlift : sharpNearestLift a x=(j:ℝ)/(a:ℝ)) (hj : j=0 ∨ j=a) :
    sharpNearestCycle a x=0 := by
  unfold sharpNearestCycle
  rw [hlift]
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  rcases hj with rfl|rfl
  · simp
  · simp [div_self haR.ne']

/-- Two selected nearest lifts cannot differ by a nonzero integer.
Thus equality of their circle representatives is equality of the
real lifts, including the equal-frequency case. -/
theorem sharpNearestCycle_eq_iff_lift_eq (a b : ℕ) (ha : 0<a) (hb : 0<b) (x : ℝ) :
    sharpNearestCycle a x=sharpNearestCycle b x ↔
      sharpNearestLift a x=sharpNearestLift b x := by
  constructor
  · intro h
    by_cases hab : a=b
    · simp [hab]
    have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
    have hbR : 0<(b:ℝ) := Nat.cast_pos.mpr hb
    have ha1 : (1:ℝ)≤a := by exact_mod_cast ha
    have hb1 : (1:ℝ)≤b := by exact_mod_cast hb
    have hA : |x-sharpNearestLift a x|≤1/2 := by
      rw [sharpNearestLift_distance a ha]
      exact (div_le_iff₀ haR).2 (by linarith [(circleGap_bounds ((a:ℝ)*x)).2])
    have hB : |x-sharpNearestLift b x|≤1/2 := by
      rw [sharpNearestLift_distance b hb]
      exact (div_le_iff₀ hbR).2 (by linarith [(circleGap_bounds ((b:ℝ)*x)).2])
    have hsmall : |x-sharpNearestLift a x|≤1/4 ∨ |x-sharpNearestLift b x|≤1/4 := by
      have hnum : 2≤a ∨ 2≤b := by omega
      rcases hnum with hnum|hnum
      · left
        have h2 : (2:ℝ)≤a := by exact_mod_cast hnum
        rw [sharpNearestLift_distance a ha]
        exact (div_le_iff₀ haR).2 (by linarith [(circleGap_bounds ((a:ℝ)*x)).2])
      · right
        have h2 : (2:ℝ)≤b := by exact_mod_cast hnum
        rw [sharpNearestLift_distance b hb]
        exact (div_le_iff₀ hbR).2 (by linarith [(circleGap_bounds ((b:ℝ)*x)).2])
    have hdist : |sharpNearestLift a x-sharpNearestLift b x|<1 := by
      have hh := abs_add_le (sharpNearestLift a x-x) (x-sharpNearestLift b x)
      rw [show sharpNearestLift a x-x+(x-sharpNearestLift b x)=
        sharpNearestLift a x-sharpNearestLift b x by ring,abs_sub_comm _ x] at hh
      rcases hsmall with hs|hs <;> linarith
    obtain ⟨k,hk⟩ := Int.fract_eq_fract.mp h
    rw [hk,abs_lt] at hdist
    have hklo : (-1:ℤ)<k := by exact_mod_cast hdist.1
    have hkhi : k<1 := by exact_mod_cast hdist.2
    have hk0 : k=0 := by omega
    rw [hk0,Int.cast_zero] at hk
    exact sub_eq_zero.mp hk
  · intro h
    exact congrArg Int.fract h

theorem sharpNearestLift_scale (g a : ℕ) (hg : 0<g) (ha : 0<a) (x : ℝ) :
    sharpNearestLift (g*a) x*(g:ℝ)=sharpNearestLift a ((g:ℝ)*x) := by
  have hgR : 0<(g:ℝ) := Nat.cast_pos.mpr hg
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  unfold sharpNearestLift
  push_cast
  rw [show (g:ℝ)*(a:ℝ)*x=(a:ℝ)*((g:ℝ)*x) by ring]
  field_simp [hgR.ne',haR.ne']

/-- Exact gcd-fold invariance of common/noncommon selected roots, with
the tie-breaking rule fixed by sharpNearestInt. -/
theorem sharpNearestCycle_eq_fold (g a b : ℕ) (hg : 0<g) (ha : 0<a) (hb : 0<b) (x : ℝ) :
    sharpNearestCycle (g*a) x=sharpNearestCycle (g*b) x ↔
      sharpNearestCycle a ((g:ℝ)*x)=sharpNearestCycle b ((g:ℝ)*x) := by
  have hgR : 0<(g:ℝ) := Nat.cast_pos.mpr hg
  rw [sharpNearestCycle_eq_iff_lift_eq _ _ (Nat.mul_pos hg ha) (Nat.mul_pos hg hb),
    sharpNearestCycle_eq_iff_lift_eq _ _ ha hb,
    ←sharpNearestLift_scale g a hg ha,←sharpNearestLift_scale g b hg hb]
  exact ⟨fun h=>congrArg (fun z : ℝ=>z*(g:ℝ)) h,
    fun h=>mul_right_cancel₀ hgR.ne' h⟩

/-- Exact roots and midpoint ties of each grid form a null set. -/
theorem sharpGrid_gap_regular_ae (a : ℕ) (ha : 0<a) :
    ∀ᵐ x : ℝ ∂volume,0<circleGap ((a:ℝ)*x) ∧ circleGap ((a:ℝ)*x)<1/2 := by
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  let E := Set.range (fun k : ℤ => (k:ℝ)/(2*(a:ℝ)))
  have hE : volume E=0 := (Set.countable_range _).measure_zero _
  have hAE : ∀ᵐ x : ℝ ∂volume,x∉E := by
    rw [ae_iff]
    simpa using hE
  filter_upwards [hAE] with x hx
  let k := sharpNearestInt ((a:ℝ)*x)
  have hd : circleGap ((a:ℝ)*x)=|(a:ℝ)*x-(k:ℝ)| := sharpNearestInt_distance _
  have hbound := circleGap_bounds ((a:ℝ)*x)
  constructor
  · by_contra! h
    have hz : circleGap ((a:ℝ)*x)=0 := le_antisymm h hbound.1
    have hdist : (a:ℝ)*x-(k:ℝ)=0 := abs_eq_zero.mp (hd.symm.trans hz)
    apply hx
    refine ⟨2*k,?_⟩
    push_cast
    field_simp [haR.ne']
    linarith
  · by_contra! h
    have ht : circleGap ((a:ℝ)*x)=1/2 := le_antisymm hbound.2 h
    have hdist : |(a:ℝ)*x-(k:ℝ)|=1/2 := hd.symm.trans ht
    apply hx
    by_cases hs : 0≤(a:ℝ)*x-(k:ℝ)
    · rw [abs_of_nonneg hs] at hdist
      refine ⟨2*k+1,?_⟩
      push_cast
      field_simp [haR.ne']
      linarith
    · rw [abs_of_nonpos (le_of_not_ge hs)] at hdist
      refine ⟨2*k-1,?_⟩
      push_cast
      field_simp [haR.ne']
      linarith

#print axioms sharpNearestInt_distance
#print axioms sharpNearestCycle_periodic
#print axioms sharpNearestLift_unit_numerator
#print axioms sharpNearestCycle_eq_fold
#print axioms sharpGrid_gap_regular_ae
end SineSquareTail
