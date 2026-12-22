/- SPDX-License-Identifier: MIT -/
import GeneralLpQuantGeometry
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

theorem circleGap_le_dist_int (x : ℝ) (k : ℤ) :
    circleGap x≤|x-(k:ℝ)| := by
  unfold circleGap
  by_cases h : k≤⌊x⌋
  · have hK : (k:ℝ)≤(⌊x⌋:ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg (sub_nonneg.mpr (hK.trans (Int.floor_le x)))]
    exact (min_le_left _ _).trans (by unfold Int.fract; linarith)
  · have hK : (⌊x⌋:ℝ)+1≤(k:ℝ) := by exact_mod_cast (show ⌊x⌋+1≤k by omega)
    rw [abs_of_nonpos (by linarith [Int.lt_floor_add_one x])]
    exact (min_le_right _ _).trans (by unfold Int.fract; linarith)

def adaptiveRadius (M q : ℕ) : ℝ := 1/(8*(q:ℝ)*(M:ℝ))

def adaptiveRationalWindow (M : ℕ) (r : RationalCyclePoint) : Set ℝ :=
  Ioc (rationalCycleReal r-adaptiveRadius M r.1.den)
      (rationalCycleReal r+adaptiveRadius M r.1.den)

theorem adaptiveRadius_pos {M q : ℕ} (hM : 0<M) (hq : 0<q) :
    0<adaptiveRadius M q := by unfold adaptiveRadius; positivity

theorem adaptiveRadius_mode {M q k : ℕ} (hM : 0<M) (hq : 0<q) (hk : k≤M) :
    (k:ℝ)*adaptiveRadius M q≤1/(8*(q:ℝ)) := by
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hq
  calc
    _ ≤ (M:ℝ)*adaptiveRadius M q :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (adaptiveRadius_pos hM hq).le
    _ = _ := by unfold adaptiveRadius; field_simp [hM0.ne',hq0.ne']

theorem adaptiveRadius_le_eighth_M {M q : ℕ} (hM : 0<M) (hq : 0<q) :
    adaptiveRadius M q≤1/(8*(M:ℝ)) := by
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  unfold adaptiveRadius
  exact one_div_le_one_div_of_le (by positivity)
    (by nlinarith [Nat.cast_nonneg (α:=ℝ) M])

/-- Exact disjointness with the adaptive denominator-specific radii. -/
theorem adaptiveRationalWindow_disjoint (M : ℕ) (hM : 0<M) :
    Set.PairwiseDisjoint {r : RationalCyclePoint | r.1.den≤M}
      (adaptiveRationalWindow M) := by
  intro r hr s hs hrs
  have hne : r.1≠s.1 := fun h => hrs (Subtype.ext h)
  have hdist := rational_pair_distance_lower r.1 s.1 hne
  have hr0 : 0<(r.1.den:ℝ) := by exact_mod_cast Rat.den_pos r.1
  have hs0 : 0<(s.1.den:ℝ) := by exact_mod_cast Rat.den_pos s.1
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  have hrM : (r.1.den:ℝ)≤M := by exact_mod_cast hr
  have hsM : (s.1.den:ℝ)≤M := by exact_mod_cast hs
  have hwide : adaptiveRadius M r.1.den+adaptiveRadius M s.1.den <
      1/((r.1.den:ℝ)*(s.1.den:ℝ)) := by
    unfold adaptiveRadius
    have he : 1/(8*(r.1.den:ℝ)*(M:ℝ))+1/(8*(s.1.den:ℝ)*(M:ℝ)) =
      ((r.1.den:ℝ)+(s.1.den:ℝ))/(8*(M:ℝ)*((r.1.den:ℝ)*(s.1.den:ℝ))) := by
      field_simp [hr0.ne',hs0.ne',hM0.ne']; ring
    rw [he]
    apply (div_lt_iff₀ (by positivity)).2
    have he' : 1/((r.1.den:ℝ)*(s.1.den:ℝ))*
        (8*(M:ℝ)*((r.1.den:ℝ)*(s.1.den:ℝ)))=8*(M:ℝ) := by
      field_simp [hr0.ne',hs0.ne']
    rw [he']
    linarith
  apply Set.disjoint_left.mpr
  intro x hx hy
  unfold adaptiveRationalWindow rationalCycleReal at hx hy
  rcases le_total (r.1:ℝ) (s.1:ℝ) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hdist
    linarith [hx.2,hy.1]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hdist
    linarith [hx.1,hy.2]

/-- All adaptive windows are contained in the same lifted unit period. -/
theorem adaptiveRationalWindow_inside (M : ℕ) (hM : 0<M)
    (r : RationalCyclePoint) (hr : r.1.den≤M) :
    adaptiveRationalWindow M r ⊆ Ioc (prefixCycleShift M) (prefixCycleShift M+1) := by
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  have hM1 : (1:ℝ)≤M := by exact_mod_cast hM
  have hδ := adaptiveRadius_le_eighth_M hM (Rat.den_pos r.1)
  have hlo := rationalCycleReal_lower M hM r hr
  have hhi := (rationalCycleReal_mem r).2
  have hshiftlo : 1/(8*(M:ℝ))<prefixCycleShift M := by
    unfold prefixCycleShift
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hshifthi : prefixCycleShift M≤1/(2*(M:ℝ)) := by
    unfold prefixCycleShift
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hnum : 1/(2*(M:ℝ))+1/(8*(M:ℝ))<1/(M:ℝ) := by field_simp; linarith
  intro x hx
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

/-- Nonresonant circle gaps retain at least seven eighths of their original
size on each adaptive window, while the resonant scaled shift is at most one half. -/
theorem adaptiveRationalWindow_relative_gap (M : ℕ) (hM : 0<M)
    (r : RationalCyclePoint) (m : ℕ) (hm : m<M)
    (hnr : ¬modeResonant m (rationalCycleReal r)) (t : ℝ)
    (ht : |t|≤adaptiveRadius M r.1.den) :
    (7/8:ℝ)*circleGap (((m:ℝ)+1)*rationalCycleReal r)≤
      circleGap (((m:ℝ)+1)*(rationalCycleReal r+t)) := by
  have hq := Rat.den_pos r.1
  have hq0 : 0<(r.1.den:ℝ) := by exact_mod_cast hq
  have hm0 : 0<(m:ℝ)+1 := by positivity
  have hbase := rational_nonresonant_mode_gap_lower r.1.den m r le_rfl hnr
  obtain ⟨k,hk⟩ := circleGap_nearest_int (((m:ℝ)+1)*(rationalCycleReal r+t))
  have htri : |((m:ℝ)+1)*rationalCycleReal r-(k:ℝ)|≤
      |((m:ℝ)+1)*(rationalCycleReal r+t)-(k:ℝ)|+|((m:ℝ)+1)*t| := by
    rw [show ((m:ℝ)+1)*rationalCycleReal r-(k:ℝ)=
      (((m:ℝ)+1)*(rationalCycleReal r+t)-(k:ℝ))-((m:ℝ)+1)*t by ring]
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le
      (((m:ℝ)+1)*(rationalCycleReal r+t)-(k:ℝ)) (-(((m:ℝ)+1)*t))
  have htM : |((m:ℝ)+1)*t|≤1/(8*(r.1.den:ℝ)) := by
    rw [abs_mul,abs_of_pos hm0]
    exact (mul_le_mul_of_nonneg_left ht hm0.le).trans
      (by simpa only [Nat.cast_succ] using adaptiveRadius_mode hM hq (Nat.succ_le_of_lt hm))
  have hnearest : circleGap (((m:ℝ)+1)*rationalCycleReal r)≤
      |((m:ℝ)+1)*rationalCycleReal r-(k:ℝ)| := by
    exact circleGap_le_dist_int _ _
  rw [hk]
  have he : 1/(8*(r.1.den:ℝ))=(1/8:ℝ)*(1/(r.1.den:ℝ)) := by ring
  rw [he] at htM
  linarith [hnearest.trans htri]

theorem adaptiveRationalWindow_separation (M : ℕ) (hM : 0<M)
    (r : RationalCyclePoint) :
    localWindowSeparation M (rationalCycleReal r) (adaptiveRadius M r.1.den)
      (1/(2*(r.1.den:ℝ))) := by
  have hq := Rat.den_pos r.1
  have hq0 : 0<(r.1.den:ℝ) := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤r.1.den := by exact_mod_cast hq
  constructor
  · intro m hm
    have h := adaptiveRadius_mode hM hq (Nat.succ_le_of_lt hm)
    have h' : 1/(8*(r.1.den:ℝ))≤(1/2:ℝ) :=
      (div_le_iff₀ (by positivity)).2 (by linarith)
    exact (by simpa only [Nat.cast_succ] using h.trans h')
  · intro m hm hnr t ht
    have h := adaptiveRationalWindow_relative_gap M hM r m hm hnr t ht
    have hb := rational_nonresonant_mode_gap_lower r.1.den m r le_rfl hnr
    have he : 1/(2*(r.1.den:ℝ))=(1/2:ℝ)*(1/(r.1.den:ℝ)) := by ring
    rw [he]
    calc
      _ ≤ (7/8:ℝ)*(1/(r.1.den:ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ (7/8:ℝ)*circleGap (((m:ℝ)+1)*rationalCycleReal r) :=
        mul_le_mul_of_nonneg_left hb (by norm_num)
      _ ≤ _ := h

#print axioms adaptiveRationalWindow_disjoint
#print axioms adaptiveRationalWindow_inside
#print axioms adaptiveRationalWindow_relative_gap
#print axioms adaptiveRationalWindow_separation
end SineSquareTail
