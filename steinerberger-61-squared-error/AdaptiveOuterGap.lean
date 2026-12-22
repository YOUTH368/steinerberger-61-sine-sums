/- SPDX-License-Identifier: MIT -/
import AdaptiveGridGeometry
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

/-- Away from all adaptive denominator windows, every finite prefix mode
has circle gap at least 1/(8M), independent of its own frequency. -/
theorem adaptiveRationalWindow_outer_gap (M : ℕ) (hM : 0<M) (x : ℝ)
    (hx : x∈Ioc (prefixCycleShift M) (prefixCycleShift M+1) \
      (⋃ r∈({r : RationalCyclePoint | r.1.den≤M} : Set RationalCyclePoint),
        adaptiveRationalWindow M r)) :
    ∀ m<M, 1/(8*(M:ℝ))≤circleGap (((m:ℝ)+1)*x) := by
  intro m hm
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  have hM1 : (1:ℝ)≤M := by exact_mod_cast hM
  have hm0 : 0<(m:ℝ)+1 := by positivity
  have hm1 : (1:ℝ)≤(m:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hma : (m:ℝ)+1≤(M:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
  obtain ⟨k,hk⟩ := circleGap_nearest_int (((m:ℝ)+1)*x)
  let r : ℝ := (k:ℝ)/((m:ℝ)+1)
  have hr : ((m:ℝ)+1)*r=(k:ℝ) := by unfold r; field_simp
  have ha : prefixCycleShift M≤1/(2*(M:ℝ)) := by
    unfold prefixCycleShift
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hlow : 1/(8*(M:ℝ))<prefixCycleShift M := by
    unfold prefixCycleShift
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hnum : 1/(2*(M:ℝ))+1/(8*(M:ℝ))≤1/(M:ℝ) := by
    field_simp
    linarith
  rw [hk,← hr,← mul_sub,abs_mul,abs_of_pos hm0]
  by_cases hr0 : r≤0
  · have hxa := hx.1.1
    have hdist : 1/(8*(M:ℝ))≤|x-r| := by
      rw [abs_of_nonneg (by linarith [prefixCycleShift_pos M])]
      linarith
    exact hdist.trans (le_mul_of_one_le_left (abs_nonneg _) hm1)
  · by_cases hr1 : r≤1
    · have hrS : r∈prefixResonantCenters M (prefixCycleShift M) (prefixCycleShift M+1) :=
        (mem_prefixResonantCenters_cycle M r).mpr
          ⟨⟨lt_of_not_ge hr0,hr1⟩,m,hm,⟨k,hr.symm⟩⟩
      obtain ⟨s,hs,hsM⟩ := prefix_resonantCycle_center_den M r hrS
      have hres : modeResonant m (rationalCycleReal s) := ⟨k,by rw [hs,hr]⟩
      have hd : s.1.den≤m+1 := Nat.le_of_dvd (Nat.succ_pos m)
        ((modeResonant_rat_iff m s.1).mp hres)
      have hdist : adaptiveRadius M s.1.den≤|x-r| := by
        by_contra! hh
        have h1 : x∈adaptiveRationalWindow M s := by
          unfold adaptiveRationalWindow
          rw [hs]
          rw [abs_lt] at hh
          exact ⟨by linarith,by linarith⟩
        exact hx.2 (mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨hsM,h1⟩⟩)
      have hd0 : 0<(s.1.den:ℝ) := by exact_mod_cast Rat.den_pos s.1
      have hdR : (s.1.den:ℝ)≤(m:ℝ)+1 := by exact_mod_cast hd
      have he : 1/(8*(M:ℝ))=(s.1.den:ℝ)*adaptiveRadius M s.1.den := by
        unfold adaptiveRadius
        field_simp [hd0.ne',hM0.ne']
      rw [he]
      exact mul_le_mul hdR hdist (adaptiveRadius_pos hM (Rat.den_pos s.1)).le hm0.le
    · have hkr : (m:ℝ)+1<(k:ℝ) := by
        rw [← hr]
        nlinarith [mul_pos hm0 (by linarith : 0<r-1)]
      have hki : (m:ℤ)+1<k := by exact_mod_cast hkr
      have hk2 : (m:ℝ)+2≤(k:ℝ) := by exact_mod_cast (show (m:ℤ)+2≤k by omega)
      have hr2 : 1+1/((m:ℝ)+1)≤r := by
        apply (mul_le_mul_iff_right₀ hm0).mp
        rw [hr,mul_add,mul_one,mul_one_div_cancel hm0.ne']
        linarith
      have hrM : 1+1/(M:ℝ)≤r := (add_le_add_right (one_div_le_one_div_of_le hm0 hma) _).trans hr2
      have hxa := hx.1.2
      have hdist : 1/(8*(M:ℝ))≤|x-r| := by
        have hpos : 0<1/(8*(M:ℝ)) := by positivity
        rw [abs_of_nonpos (by linarith)]
        linarith
      exact hdist.trans (le_mul_of_one_le_left (abs_nonneg _) hm1)

#print axioms adaptiveRationalWindow_outer_gap
end SineSquareTail
