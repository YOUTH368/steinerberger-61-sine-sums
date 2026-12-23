/- SPDX-License-Identifier: MIT -/
import AdaptiveResidueActual
import SharpPairResidues
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global SineGeneralP

/-- Exact actual circle reciprocal-gap moment on the coprime grid. -/
theorem actualCoprimeResidue_one_le (a b : ℕ) (ha : 0<a) (hc : a.Coprime b) :
    (∑ j∈(range a).erase 0, (circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ)))⁻¹) ≤
      2*(a:ℝ)*(1+Real.log a) := by
  have hset : (range a).filter (fun j => (b*j)%a≠0) = (range a).erase 0 := by
    ext j
    simp only [mem_filter, Finset.mem_range, mem_erase]
    constructor
    · rintro ⟨hj,hn⟩
      exact ⟨fun h => hn (by simp [h]),hj⟩
    · rintro ⟨hj0,hj⟩
      refine ⟨hj,fun hm => hj0 ?_⟩
      have hd : a∣b*j := Nat.dvd_of_mod_eq_zero hm
      have hd' : a∣j := hc.dvd_of_dvd_mul_left hd
      exact Nat.eq_zero_of_dvd_of_lt hd' hj
  have h := nonzeroResidueSum_one_le 1 a b ha hc
  unfold nonzeroResidueSum at h
  rw [one_mul,hset] at h
  push_cast at h
  simp only [mul_one] at h
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro j _
  rw [← Nat.cast_mul,inverse_circleGap_natRatio a (b*j) ha]

/-- The distance to the integer lattice is 1-Lipschitz, in the one-sided
form needed for the nearest-grid estimate. -/
theorem circleGap_le_abs_sub_add (x y : ℝ) :
    circleGap x≤ |x-y|+circleGap y := by
  obtain ⟨k,hk⟩ := circleGap_nearest_int y
  rw [hk]
  calc
    _ ≤ |x-(k:ℝ)| := circleGap_le_dist_int x k
    _ = |x-y+(y-(k:ℝ))| := by ring_nf
    _ ≤ _ := abs_add_le _ _

/-- The nearest grid numerator on the unit interval lies between 0 and a;
this form avoids a choice of nearest grid at ties. -/
theorem nearest_grid_actual (a : ℕ) (ha : 0<a) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    ∃ j : ℕ, j≤a ∧ |x-(j:ℝ)/(a:ℝ)|=circleGap ((a:ℝ)*x)/(a:ℝ) := by
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  obtain ⟨k,hk⟩ := circleGap_nearest_int ((a:ℝ)*x)
  have hb := (circleGap_bounds ((a:ℝ)*x)).2
  rw [hk,abs_le] at hb
  have h0 : 0≤(a:ℝ)*x := mul_nonneg haR.le hx.1
  have h1 : (a:ℝ)*x ≤ (a:ℝ) := by nlinarith [hx.2]
  have hk0 : 0≤k := by
    by_contra! h
    have h' : (k:ℝ)≤ -1 := by exact_mod_cast (show k≤-1 by omega)
    linarith
  have hkA : k≤(a:ℤ) := by
    by_contra! h
    have h' : (a:ℝ)+1≤(k:ℝ) := by exact_mod_cast (show (a:ℤ)+1≤k by omega)
    linarith
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  refine ⟨j,by exact_mod_cast hkA,?_⟩
  rw [hk]
  push_cast
  conv_rhs => rw [show |(a:ℝ)*x-(j:ℝ)| / (a:ℝ)=|((a:ℝ)*x-(j:ℝ))/(a:ℝ)| by rw [abs_div,abs_of_pos haR]]
  congr 1
  field_simp

def nearestPairCell (a j : ℕ) : Set ℝ :=
  {x | |x-(j:ℝ)/(a:ℝ)| ≤ 1/(2*(a:ℝ))}

theorem nearestGrid_in_cell (a j : ℕ) (ha : 0<a) (x : ℝ)
    (h : |x-(j:ℝ)/(a:ℝ)|=circleGap ((a:ℝ)*x)/(a:ℝ)) :
    x∈nearestPairCell a j := by
  change |x-(j:ℝ)/(a:ℝ)| ≤ 1/(2*(a:ℝ))
  rw [h]
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  calc
    _ ≤ (1/2)/(a:ℝ) := div_le_div_of_nonneg_right (circleGap_bounds _).2 haR.le
    _ = _ := by ring

theorem cosTailError_times_gap_le (n : ℕ) (hn : 0<n) (y : ℝ) :
    (n:ℝ)*circleGap y* |cosTailError n y| ≤ 1/2 := by
  have hg := (circleGap_bounds y).1
  rcases hg.eq_or_lt with h|h
  · rw [← h]
    simp
  · have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr hn
    have hbound := (cosHarmonic_logSin_two_regimes n hn y h).1
    change |cosTailError n y| ≤ _ at hbound
    calc
      _ ≤ (n:ℝ)*circleGap y*(1/(2*circleGap y*((n+1:ℕ):ℝ))) :=
         mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (n:ℝ)/(2*((n:ℝ)+1)) := by push_cast; field_simp
      _ ≤ 1/2 := by apply (div_le_iff₀ (by positivity)).2; linarith

/-- If the chosen nearest a-grid cell is common (j=0 or j=a),
the normalized pair first moment is controlled by the other factor. -/
theorem pair_common_pointwise (n a b j : ℕ) (hn : 0<n) (ha : 0<a) (x : ℝ)
    (hj : j=0 ∨ j=a)
    (hnear : |x-(j:ℝ)/(a:ℝ)|=circleGap ((a:ℝ)*x)/(a:ℝ)) :
    (n:ℝ)*circleGap x* |cosTailError n ((a:ℝ)*x)| * |cosTailError n ((b:ℝ)*x)|
      ≤ |cosTailError n ((b:ℝ)*x)| / (2*(a:ℝ)) := by
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  have hg : circleGap x≤circleGap ((a:ℝ)*x)/(a:ℝ) := by
    rw [← hnear]
    rcases hj with rfl|rfl
    · simpa using circleGap_le_dist_int x 0
    · simpa only [div_self haR.ne',Int.cast_one] using circleGap_le_dist_int x 1
  apply le_trans (b := (n:ℝ)*(circleGap ((a:ℝ)*x)/(a:ℝ) ) * |cosTailError n ((a:ℝ)*x)| * |cosTailError n ((b:ℝ)*x)|)
  · gcongr
  · rw [show (n:ℝ)*(circleGap ((a:ℝ)*x)/(a:ℝ) ) * |cosTailError n ((a:ℝ)*x)| * |cosTailError n ((b:ℝ)*x)| =
      ((n:ℝ)*circleGap ((a:ℝ)*x ) * |cosTailError n ((a:ℝ)*x)| ) * |cosTailError n ((b:ℝ)*x)| / (a:ℝ) by ring]
    have h := mul_le_mul_of_nonneg_right (cosTailError_times_gap_le n hn ((a:ℝ)*x)) (abs_nonneg (cosTailError n ((b:ℝ)*x)))
    calc
      _ ≤ ((1:ℝ)/2* |cosTailError n ((b:ℝ)*x)|)/(a:ℝ) := div_le_div_of_nonneg_right h haR.le
      _ = _ := by ring

/-- Nearest-grid branch: the noncommon rational center supplies twice the
actual gap lower bound for the other mode. -/
theorem pair_noncommon_center_gap (a b j : ℕ) (ha : 0<a) (hb : 0<b)
    (x : ℝ)
    (hnear : |x-(j:ℝ)/(a:ℝ)|=circleGap ((a:ℝ)*x)/(a:ℝ))
    (hclosest : circleGap ((a:ℝ)*x)/(a:ℝ)≤circleGap ((b:ℝ)*x)/(b:ℝ)) :
    circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ))≤2*circleGap ((b:ℝ)*x) := by
  have hbR : 0<(b:ℝ) := Nat.cast_pos.mpr hb
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  have ht := circleGap_le_abs_sub_add ((b:ℝ)*(j:ℝ)/(a:ℝ)) ((b:ℝ)*x)
  have he : |(b:ℝ)*(j:ℝ)/(a:ℝ)-(b:ℝ)*x|=(b:ℝ ) * |x-(j:ℝ)/(a:ℝ)| := by
    rw [show (b:ℝ)*(j:ℝ)/(a:ℝ)-(b:ℝ)*x= -((b:ℝ)*(x-(j:ℝ)/(a:ℝ))) by ring,abs_neg,abs_mul,abs_of_pos hbR]
  rw [he,hnear] at ht
  have h := (mul_le_mul_of_nonneg_left hclosest hbR.le)
  rw [show (b:ℝ)*(circleGap ((b:ℝ)*x)/(b:ℝ))=circleGap ((b:ℝ)*x) by field_simp] at h
  linarith

theorem coprime_noncommon_positive_gap (a b j : ℕ) (ha : 0<a) (hc : a.Coprime b)
    (hj : 0<j) (hja : j<a) : 0<circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ)) := by
  rw [← Nat.cast_mul,circleGap_natRatio a (b*j) ha]
  have hp : b*j%a≠0 := by
    intro hz
    exact hj.ne' (Nat.eq_zero_of_dvd_of_lt (hc.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hz)) hja)
  have ht : 0<min (b*j%a) (a-b*j%a) := by
    have h := Nat.mod_lt (b*j) ha
    omega
  exact div_pos (by exact_mod_cast ht) (by positivity)

/-- Noncommon nearest cell: sharp pointwise bound for the actual product. -/
theorem pair_noncommon_pointwise (n a b j : ℕ) (hn : 0<n) (ha : 0<a) (hb : 0<b)
    (hc : a.Coprime b) (hj : 0<j) (hja : j<a) (x : ℝ)
    (hnear : |x-(j:ℝ)/(a:ℝ)|=circleGap ((a:ℝ)*x)/(a:ℝ))
    (hclosest : circleGap ((a:ℝ)*x)/(a:ℝ)≤circleGap ((b:ℝ)*x)/(b:ℝ)) :
    (n:ℝ)*circleGap x* |cosTailError n ((a:ℝ)*x)| * |cosTailError n ((b:ℝ)*x)|
      ≤ |cosTailError n ((a:ℝ)*x)| / (2*circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ))) := by
  let d := circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ))
  have hd : 0<d := coprime_noncommon_positive_gap a b j ha hc hj hja
  have hgap : d≤2*circleGap ((b:ℝ)*x) := pair_noncommon_center_gap a b j ha hb x hnear hclosest
  have hscalar := cosTailError_times_gap_le n hn ((b:ℝ)*x)
  have hmul : (n:ℝ)*d* |cosTailError n ((b:ℝ)*x)| ≤ 1 := by
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg n))
      (abs_nonneg (cosTailError n ((b:ℝ)*x)))
    linarith
  have h₂ : (n:ℝ ) * |cosTailError n ((b:ℝ)*x)| ≤ 1/d := by
    apply (le_div_iff₀ hd).2
    nlinarith only [hmul]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (abs_nonneg (cosTailError n ((a:ℝ)*x)))
  have h₄ := mul_le_mul_of_nonneg_right (circleGap_bounds x).2
    (show 0≤(n:ℝ ) * |cosTailError n ((a:ℝ)*x)| * |cosTailError n ((b:ℝ)*x)| by positivity)
  calc
    _ ≤ (1/2)*((n:ℝ ) * |cosTailError n ((a:ℝ)*x)| * |cosTailError n ((b:ℝ)*x)|) := by nlinarith
    _ ≤ (1/2)*(|cosTailError n ((a:ℝ)*x)| * (1/d)) := by nlinarith
    _ = _ := by unfold d; ring

#print axioms actualCoprimeResidue_one_le
#print axioms nearest_grid_actual
#print axioms pair_common_pointwise
#print axioms pair_noncommon_pointwise
end SineSquareTail
