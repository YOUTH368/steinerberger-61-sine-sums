/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticBandFloor
import NormalizedQuarticIntegerGrid
import NormalizedQuarticQ2Grid
import NormalizedQuarticQ3Grid
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace NormalizedQuarticBox
open SineResonance

theorem minAbsInt_le_max (a b : ℤ) : minAbsInt a b≤maxAbsInt a b := by
  unfold minAbsInt maxAbsInt
  split
  · omega
  · exact (min_le_left _ _).trans (le_max_left _ _)

theorem maxAbsInt_le_of_bounds (a b : ℤ) (R : ℕ)
    (ha : -(R:ℤ)≤a) (hab : a≤b) (hb : b≤(R:ℤ)) :
    maxAbsInt a b≤R := by
  unfold maxAbsInt
  have h1 : a.natAbs≤R := by omega
  have h2 : b.natAbs≤R := by omega
  exact max_le h1 h2

/-- All q2 certificate boxes and their third-coordinate intervals lie
inside [-34,34] in H=2 integer units. A prefix containing 1..130 and band
cutoff B≥130 certainly includes every required density contribution. -/
theorem q2_enclosed_floor (S : Finset ℕ) (w : ℕ→ℝ) (B : ℕ) (hB : 130≤B)
    (a b : ℤ) (x : ℝ) (ha : -34≤a) (hab : a≤b) (hb : b≤34)
    (hax : (a:ℝ)/2≤x) (hbx : x≤(b:ℝ)/2)
    (hw : ∀k∈S,0≤w k)
    (hcontains : ∀k : ℕ,0 < k→k≤130→k∈S)
    (hweight : ∀k∈S,0 < k→(56/100:ℝ)/(k:ℝ)^2≤w k) :
    (lower 2 56 100 a b:ℝ)/(den:ℝ)≤weightedBandKernel S w B x := by
  have hmax := maxAbsInt_le_of_bounds a b 34 (by simpa using ha) hab (by simpa using hb)
  have hmin := (minAbsInt_le_max a b).trans hmax
  have hmn : minAbsInt a b/2≤17 := by omega
  have hxb := (interval_abs_scaled a b 2 (by decide) x hax hbx).2
  have hmaxR : (maxAbsInt a b:ℝ)≤34 := by exact_mod_cast hmax
  have hBR : (130:ℝ)≤B := by exact_mod_cast hB
  have hxB : |x|≤(B:ℝ) := by norm_num at hxb; linarith
  apply q2_interval_lower S w B 2 a b x (by decide) hax hbx hxB hw
  · intro i hi
    have hi' := Finset.mem_range.1 hi
    exact hcontains (i+1) (by omega) (by omega)
  · intro i hi
    have hi' := Finset.mem_range.1 hi
    exact hweight (i+1) (hcontains _ (by omega) (by omega)) (by omega)

/-- All compressed q3 intervals lie inside [-386,386] in H=3 units.
The exact q3P table extends through n=130, hence the integer prefix
lower is legitimate over every relevant third-coordinate box. -/
theorem q3_enclosed_floor (S : Finset ℕ) (w : ℕ→ℝ) (B : ℕ) (hB : 130≤B)
    (a b : ℤ) (x : ℝ) (ha : -386≤a) (hab : a≤b) (hb : b≤386)
    (hax : (a:ℝ)/3≤x) (hbx : x≤(b:ℝ)/3)
    (hw : ∀k∈S,0≤w k)
    (hcontains : ∀k : ℕ,0 < k→k≤130→k∈S)
    (hweight : ∀k∈S,0 < k→(59/100:ℝ)*36/(36*(k:ℝ)^2-1)≤w k) :
    (q3lower a b:ℝ)/(den:ℝ)≤weightedBandKernel S w B x := by
  have hmax := maxAbsInt_le_of_bounds a b 386 (by simpa using ha) hab (by simpa using hb)
  have hmin := (minAbsInt_le_max a b).trans hmax
  have hmn : minAbsInt a b/3≤128 := by omega
  have hxb := (interval_abs_scaled a b 3 (by decide) x hax hbx).2
  have hmaxR : (maxAbsInt a b:ℝ)≤386 := by exact_mod_cast hmax
  have hBR : (130:ℝ)≤B := by exact_mod_cast hB
  have hxB : |x|≤(B:ℝ) := by norm_num at hxb; linarith
  apply q3_interval_lower S w B a b x hax hbx hxB (by omega) hw
  · intro i hi
    have hi' := Finset.mem_range.1 hi
    exact hcontains (i+1) (by omega) (by omega)
  · intro i hi
    have hi' := Finset.mem_range.1 hi
    exact hweight (i+1) (hcontains _ (by omega) (by omega)) (by omega)


theorem q2_box_sum_eq :
    integerGridSum (Finset.range 32) q2Left q2Right (lower 2 56 100) 1=q2GridSum := by
  unfold integerGridSum q2GridSum
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hi' : (q2Right i-q2Left i).natAbs=1 := by unfold q2Right q2Left; omega
  have hj' : (q2Right j-q2Left j).natAbs=1 := by unfold q2Right q2Left; omega
  simp only [hi',hj',mul_one]

theorem q3_box_sum_eq (m : ℤ) :
    integerGridSum (Finset.range 78) q3Left q3Right q3lower m=q3GridSum m := rfl

theorem q3_box_threshold (m : ℤ) (hm : m=1∨m=2) :
    (1/3:ℝ)<(q3GridSum m:ℝ)/((den:ℝ)^3*(3:ℝ)^2) := by
  rcases hm with rfl|rfl
  · rw [q3GridSum1_exact];norm_num [den]
  · rw [q3GridSum2_exact];norm_num [den]

/-- Actual finite q3 cubic cosine coefficients at 1/3 and 2/3 are strictly
>1/3, the kernel-certified weaker threshold sufficient for qualitative
normalized max-BL nonconvergence. -/
theorem actual_finite_q3_cubic_lower (m : ℤ) (hm : m=1∨m=2) (S : Finset ℕ) (w : ℕ→ℝ)
    (hS0 : ∀k∈S,0 < k) (hw : ∀k∈S,0≤w k)
    (hcontains : ∀k : ℕ,0 < k→k≤130→k∈S)
    (hweight : ∀k∈S,0 < k→(59/100:ℝ)*36/(36*(k:ℝ)^2-1)≤w k) :
    (1/3:ℝ)<∫ y,finiteResProfile S w y^3*Real.cos (2*Real.pi*((m:ℝ)/3)*y) := by
  have hlim := weightedBandProduct_limit S w ((m:ℝ)/3) hS0
  apply lt_of_lt_of_le (q3_box_threshold m hm) (ge_of_tendsto hlim ?_)
  filter_upwards [eventually_ge_atTop (130:ℕ)] with B hB
  have hwidth (i : ℕ) (hi : i∈Finset.range 78) : q3Left i≤q3Right i :=
    q3Width_finite ⟨i,Finset.mem_range.1 hi⟩
  have hbound (i : ℕ) (hi : i∈Finset.range 78) : -192≤q3Left i ∧ q3Right i≤192 :=
    q3Bounds_finite ⟨i,Finset.mem_range.1 hi⟩
  have hlocal := integerGrid_lower (Finset.range 78) q3Left q3Right q3lower m 3
    (weightedBandKernel S w B) (by decide)
    (weightedBandProduct_integrable S w B ((m:ℝ)/3) hS0)
    (fun x=>weightedBandKernel_nonneg S w B x hw) hwidth
    (fun i hi j hj hij=>q3Order_finite ⟨i,Finset.mem_range.1 hi⟩ ⟨j,Finset.mem_range.1 hj⟩ hij)
    ?_ ?_
  · rw [q3_box_sum_eq] at hlocal
    exact hlocal
  · intro i hi x hx
    apply q3_enclosed_floor S w B hB (q3Left i) (q3Right i) x _ (hwidth i hi) _
      hx.1.le hx.2 hw hcontains hweight
    all_goals have h := hbound i hi;omega
  · intro i hi j hj x hx
    apply q3_enclosed_floor S w B hB (m-q3Right i-q3Right j) (m-q3Left i-q3Left j) x _ _ _
      hx.1 hx.2 hw hcontains hweight
    all_goals have h1 := hbound i hi;have h2 := hbound j hj;have h3 := hwidth i hi;have h4 := hwidth j hj;omega

#print axioms actual_finite_q3_cubic_lower
end NormalizedQuarticBox
