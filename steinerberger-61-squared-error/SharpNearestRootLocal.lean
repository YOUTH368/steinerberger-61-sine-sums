/- SPDX-License-Identifier: MIT -/
import SharpNearestRootSelector
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

/-- A real point less than half a unit from an integer has that unique
selected nearest integer. -/
theorem sharpNearestInt_eq_of_abs_lt_half (x : ℝ) (k : ℤ) (h : |x-(k:ℝ)|<1/2) :
    sharpNearestInt x=k := by
  have hnear := sharpNearestInt_distance x
  have hle := circleGap_le_dist_int x k
  rw [hnear] at hle
  have hsum := abs_add_le ((sharpNearestInt x:ℝ)-x) (x-(k:ℝ))
  rw [show (sharpNearestInt x:ℝ)-x+(x-(k:ℝ))=
      (sharpNearestInt x:ℝ)-(k:ℝ) by ring,abs_sub_comm _ x] at hsum
  have habs : |((sharpNearestInt x-k:ℤ):ℝ)|<1 := by
    push_cast
    linarith
  rw [abs_lt] at habs
  have hlo : (-1:ℤ)<sharpNearestInt x-k := by exact_mod_cast habs.1
  have hhi : sharpNearestInt x-k<1 := by exact_mod_cast habs.2
  omega

theorem sharpCircleGap_add_int (x : ℝ) (k : ℤ) :
    circleGap (x+(k:ℝ))=circleGap x := by
  unfold circleGap
  rw [Int.fract_add_intCast]

theorem sharpCircleGap_eq_abs_half (x : ℝ) (hx : |x|≤1/2) :
    circleGap x=|x| := by
  have hle : circleGap x≤|x| := by simpa using circleGap_le_dist_int x 0
  apply le_antisymm hle
  obtain ⟨k,hk⟩ := circleGap_nearest_int x
  by_cases hk0 : k=0
  · rw [hk,hk0];simp
  · have hkabs : (1:ℝ)≤ |(k:ℝ)| := by exact_mod_cast (show (1:ℤ)≤|k| by have hh := abs_pos.mpr hk0; omega)
    have hsum := abs_add_le x ((k:ℝ)-x)
    rw [show x+((k:ℝ)-x)=(k:ℝ) by ring,abs_sub_comm _ x,←hk] at hsum
    linarith

/-- Actual selected root assignment agrees with resonance and the scaled
half-cell condition, away from nearest-grid ties. The point r is a lift
of the rational root, not assumed to lie in a particular fundamental interval. -/
theorem sharpNearestCycle_eq_root_iff (a : ℕ) (ha : 0<a) (r z : ℝ)
    (hz : |z|≤1/2) (hregular : circleGap ((a:ℝ)*(r+z))<1/2) :
    sharpNearestCycle a (r+z)=Int.fract r ↔
      ((a:ℝ)*r∈Set.range (Int.cast : ℤ→ℝ)) ∧ |(a:ℝ)*z|≤1/2 := by
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  let x := r+z
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Int.fract_eq_fract.mp h
    change sharpNearestLift a x-r=(k:ℝ) at hk
    have hklift : (sharpNearestInt ((a:ℝ)*x):ℝ)/(a:ℝ)-r=(k:ℝ) := hk
    have hres : (a:ℝ)*r∈Set.range (Int.cast : ℤ→ℝ) := by
      refine ⟨sharpNearestInt ((a:ℝ)*x)-(a:ℤ)*k,?_⟩
      push_cast
      field_simp [haR.ne'] at hklift
      nlinarith only [hklift]
    refine ⟨hres,?_⟩
    have hgap : circleGap z≤circleGap ((a:ℝ)*x)/(a:ℝ) := by
      calc
        _ ≤ |z-(k:ℝ)| := circleGap_le_dist_int z k
        _ = |x-sharpNearestLift a x| := by
          congr 1
          dsimp [x] at *
          linarith only [hk]
        _ = _ := sharpNearestLift_distance a ha x
    rw [sharpCircleGap_eq_abs_half z hz] at hgap
    rw [abs_mul,abs_of_pos haR]
    have ht := (le_div_iff₀ haR).mp hgap
    exact (by nlinarith only [ht,(circleGap_bounds ((a:ℝ)*x)).2])
  · rintro ⟨⟨k,hk⟩,hcell⟩
    have he : (a:ℝ)*(r+z)=(a:ℝ)*z+(k:ℝ) := by rw [hk];ring
    rw [he,sharpCircleGap_add_int,sharpCircleGap_eq_abs_half _ hcell] at hregular
    have hdist : |(a:ℝ)*(r+z)-(k:ℝ)|<1/2 := by rw [he,add_sub_cancel_right];exact hregular
    have hnear := sharpNearestInt_eq_of_abs_lt_half _ k hdist
    unfold sharpNearestCycle sharpNearestLift
    rw [hnear,hk]
    rw [mul_div_cancel_left₀ r haR.ne']

/-- Affine version of the regular-gap almost-everywhere statement, so
scaled circle lifts may discard every finite set of ties/roots. -/
theorem sharpAffine_gap_regular_ae (a c : ℝ) (ha : a≠0) :
    ∀ᵐ y : ℝ ∂volume,0<circleGap (a*y+c) ∧ circleGap (a*y+c)<1/2 := by
  let E := Set.range (fun k : ℤ => ((k:ℝ)/(2:ℝ)-c)/a)
  have hE : volume E=0 := (Set.countable_range _).measure_zero _
  have hAE : ∀ᵐ y : ℝ ∂volume,y∉E := by
    rw [ae_iff]
    simpa using hE
  filter_upwards [hAE] with y hy
  let k := sharpNearestInt (a*y+c)
  have hd : circleGap (a*y+c)=|a*y+c-(k:ℝ)| := sharpNearestInt_distance _
  have hbound := circleGap_bounds (a*y+c)
  constructor
  · by_contra! h
    have hz : circleGap (a*y+c)=0 := le_antisymm h hbound.1
    have hdist : a*y+c-(k:ℝ)=0 := abs_eq_zero.mp (hd.symm.trans hz)
    apply hy
    refine ⟨2*k,?_⟩
    push_cast
    field_simp [ha]
    linarith
  · by_contra! h
    have ht : circleGap (a*y+c)=1/2 := le_antisymm hbound.2 h
    have hdist : |a*y+c-(k:ℝ)|=1/2 := hd.symm.trans ht
    apply hy
    by_cases hs : 0≤a*y+c-(k:ℝ)
    · rw [abs_of_nonneg hs] at hdist
      refine ⟨2*k+1,?_⟩
      push_cast
      field_simp [ha]
      linarith
    · rw [abs_of_nonpos (le_of_not_ge hs)] at hdist
      refine ⟨2*k-1,?_⟩
      push_cast
      field_simp [ha]
      linarith

#print axioms sharpNearestInt_eq_of_abs_lt_half
#print axioms sharpNearestCycle_eq_root_iff
#print axioms sharpAffine_gap_regular_ae
end SineSquareTail
