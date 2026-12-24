/- SPDX-License-Identifier: MIT -/
import ActualFiniteModeCellMeasure
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail Stein61Rate Stein61 Stein61Fourier SingleModeSuperquadratic

def rationalGrid (Q : ℕ) : Finset ℝ := (Finset.range Q).image (rationalCenter Q)
def gridCell (δ r : ℝ) : Set ℝ := Icc (r-δ) (r+δ)
def gridPeriod (δ : ℝ) : Set ℝ := Icc (-δ) (1-δ)
def gridCellUnion (Q : ℕ) (δ : ℝ) : Set ℝ := ⋃ r∈rationalGrid Q, gridCell δ r
def gridRemainder (Q : ℕ) (δ : ℝ) : Set ℝ := gridPeriod δ \ gridCellUnion Q δ
def gridRadius (S : Finset ℕ) (Q : ℕ) : ℝ := finiteModeSafeRadius S Q/2

theorem rationalGrid_mem (Q : ℕ) (r : ℝ) :
    r∈rationalGrid Q ↔ ∃ h<Q,rationalCenter Q h=r := by
  simp [rationalGrid,Finset.mem_image,Finset.mem_range]

theorem rationalGrid_nonempty (Q : ℕ) (hQ : 0<Q) : (rationalGrid Q).Nonempty :=
    ⟨rationalCenter Q 0,(rationalGrid_mem Q _).2 ⟨0,hQ,rfl⟩⟩

theorem rationalGrid_bounds (Q : ℕ) (hQ : 0<Q) (r : ℝ) (hr : r∈rationalGrid Q) :
    0≤r ∧ r≤1-1/(Q:ℝ) := by
  obtain ⟨h,hh,rfl⟩ := (rationalGrid_mem Q r).1 hr
  have hQ' : 0<(Q:ℝ) := by exact_mod_cast hQ
  have hh' : (h:ℝ)+1≤Q := by exact_mod_cast (show h+1≤Q by omega)
  unfold rationalCenter
  refine ⟨by positivity,?_⟩
  have h : (h:ℝ)/(Q:ℝ)+1/(Q:ℝ)≤1 := by rw [←add_div]; exact (div_le_one hQ').2 hh'
  linarith

theorem rationalGrid_Ico (Q : ℕ) (hQ : 0<Q) (r : ℝ) (hr : r∈rationalGrid Q) :
    r∈Ico (0:ℝ) 1 := by
  have h := rationalGrid_bounds Q hQ r hr
  exact ⟨h.1,by linarith [show 0<1/(Q:ℝ) by positivity]⟩

theorem rationalGrid_separation (Q : ℕ) (hQ : 0<Q) (r t : ℝ)
    (hr : r∈rationalGrid Q) (ht : t∈rationalGrid Q) (hne : r≠t) :
    1/(Q:ℝ)≤|r-t| := by
  obtain ⟨a,ha,rfl⟩ := (rationalGrid_mem Q r).1 hr
  obtain ⟨b,hb,rfl⟩ := (rationalGrid_mem Q t).1 ht
  have hab : a≠b := by intro h; exact hne (by rw [h])
  have hQ' : 0<(Q:ℝ) := by exact_mod_cast hQ
  unfold rationalCenter
  rw [←sub_div,abs_div,abs_of_pos hQ']
  apply div_le_div_of_nonneg_right _ hQ'.le
  rw [le_abs]
  rcases lt_or_gt_of_ne hab with h|h
  · right
    have hh : (a:ℝ)+1≤b := by exact_mod_cast (show a+1≤b by omega)
    linarith
  · left
    have hh : (b:ℝ)+1≤a := by exact_mod_cast (show b+1≤a by omega)
    linarith

theorem gridRadius_conditions (S : Finset ℕ) (Q : ℕ) (hQ : 0<Q) :
    0<gridRadius S Q ∧ gridRadius S Q≤1/2 ∧
    2*gridRadius S Q<1/(Q:ℝ) ∧ (∀ m∈S,(m:ℝ)*gridRadius S Q≤1/(2*(Q:ℝ))) := by
  obtain ⟨hd,hd2,hs⟩ := finiteModeSafeRadius_conditions S Q hQ
  have hQ' : 0<(Q:ℝ) := by exact_mod_cast hQ
  have hSum : 0≤∑ m∈S,(m:ℝ) := Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _
  have hSafe : finiteModeSafeRadius S Q≤1/(2*(Q:ℝ)) := by
    unfold finiteModeSafeRadius
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  unfold gridRadius
  refine ⟨by positivity,by linarith,?_,?_⟩
  · have hh : 1/(2*(Q:ℝ))<1/(Q:ℝ) := one_div_lt_one_div_of_lt hQ' (by linarith)
    linarith
  · intro m hm
    have h := hs m hm
    nlinarith

theorem gridCell_subset_period (Q : ℕ) (hQ : 0<Q) (δ : ℝ) (_hδ : 0≤δ) (hδQ : 2*δ≤1/(Q:ℝ))
    (r : ℝ) (hr : r∈rationalGrid Q) :
    gridCell δ r⊆gridPeriod δ := by
  have hh := rationalGrid_bounds Q hQ r hr
  intro x hx
  exact ⟨by linarith [hx.1,hh.1],by linarith [hx.2,hh.2]⟩

theorem gridCells_disjoint (Q : ℕ) (hQ : 0<Q) (δ : ℝ) (hδQ : 2*δ<1/(Q:ℝ)) :
    Set.PairwiseDisjoint (↑(rationalGrid Q)) (gridCell δ) := by
  intro r hr t ht hne
  change Disjoint (gridCell δ r) (gridCell δ t)
  rw [Set.disjoint_left]
  intro x hx hy
  have h := rationalGrid_separation Q hQ r t hr ht hne
  have h2 : |r-t|≤2*δ := by
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  linarith

theorem gridCellUnion_measurable (Q : ℕ) (δ : ℝ) : MeasurableSet (gridCellUnion Q δ) := by
  unfold gridCellUnion gridCell
  exact Finset.measurableSet_biUnion _ fun _ _=>measurableSet_Icc

theorem gridRemainder_measurable (Q : ℕ) (δ : ℝ) : MeasurableSet (gridRemainder Q δ) :=
  measurableSet_Icc.diff (gridCellUnion_measurable Q δ)

theorem gridCellUnion_subset_period (Q : ℕ) (hQ : 0<Q) (δ : ℝ) (hδ : 0≤δ) (hδQ : 2*δ≤1/(Q:ℝ)) :
    gridCellUnion Q δ⊆gridPeriod δ := by
  intro x hx
  unfold gridCellUnion at hx
  obtain ⟨r,hr,hx'⟩ := Set.mem_iUnion₂.mp hx
  exact gridCell_subset_period Q hQ δ hδ hδQ r hr hx'

/-- If every positive mode divides Q, the complement of disjoint small
Q-grid cells contains no nearby integer phase of any supported mode. -/
theorem remainder_gap_lower (Q m : ℕ) (hQ : 0<Q) (hm : 0<m) (hdiv : m∣Q)
    (δ x : ℝ) (hδ : 0<δ) (hsmall : (m:ℝ)*δ≤1/(2*(Q:ℝ))) (hδ2 : δ≤1/2)
    (hx : x∈gridRemainder Q δ) : δ≤circleGap ((m:ℝ)*x) := by
  by_contra! hbad
  obtain ⟨k,hk⟩ := circleGap_nearest_int ((m:ℝ)*x)
  rw [hk,abs_lt] at hbad
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hm1 : 1≤(m:ℝ) := by exact_mod_cast hm
  have hQ' : 0<(Q:ℝ) := by exact_mod_cast hQ
  have hQ1 : 1≤(Q:ℝ) := by exact_mod_cast hQ
  have hsmall' : (m:ℝ)*δ≤1/2 := hsmall.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hx1 : -δ≤x := hx.1.1
  have hx2 : x≤1-δ := hx.1.2
  have hkLow : (-1:ℝ)<(k:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hx1 hm'.le
    nlinarith [hbad.1,hbad.2]
  have hkHigh : (k:ℝ)<m := by
    have hh := mul_le_mul_of_nonneg_left hx2 hm'.le
    have hMδ := mul_le_mul_of_nonneg_right hm1 hδ.le
    nlinarith [hbad.1,hbad.2]
  have hk0 : 0≤k := by
    have hk' : (-1:ℤ)<k := by exact_mod_cast hkLow
    omega
  obtain ⟨a,rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  push_cast at hbad hkHigh
  have ha : a<m := by exact_mod_cast hkHigh
  obtain ⟨d,hd⟩ := hdiv
  have hd0 : 0<d := by
    by_contra! h
    have hdZero : d=0 := by omega
    rw [hdZero,Nat.mul_zero] at hd
    omega
  let r := rationalCenter Q (a*d)
  have hR : r∈rationalGrid Q := by
    apply (rationalGrid_mem Q r).2
    refine ⟨a*d,?_,rfl⟩
    rw [hd]
    exact Nat.mul_lt_mul_of_pos_right ha hd0
  have hEq : r=(a:ℝ)/(m:ℝ) := by
    unfold r rationalCenter
    rw [hd]
    push_cast
    have hdR : (d:ℝ)≠0 := by exact_mod_cast hd0.ne'
    field_simp
  have hnear : |x-r|≤δ := by
    rw [hEq,←mul_div_cancel_left₀ x hm'.ne',←sub_div,abs_div,abs_of_pos hm']
    apply (div_le_iff₀ hm').2
    have h1 : |(m:ℝ)*x-(a:ℝ)|≤δ := abs_le.mpr ⟨hbad.1.le,hbad.2.le⟩
    exact h1.trans (by nlinarith)
  have hxCell : x∈gridCell δ r := by
    have hh := abs_le.mp hnear
    exact ⟨by linarith,by linarith⟩
  exact hx.2 (Set.mem_iUnion₂.mpr ⟨r,hR,hxCell⟩)

#print axioms gridCells_disjoint
#print axioms remainder_gap_lower
end SineResonance
