/- SPDX-License-Identifier: MIT -/
import GeneralLpWindowSeparation

set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

private theorem finite_positive_lower {α : Type*} (S : Finset α) (f : α → ℝ)
    (h : ∀ x∈S, 0 < f x) : ∃ d : ℝ, 0 < d ∧ ∀ x∈S, d ≤ f x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | insert a S ha ih =>
    obtain ⟨d,hd,hD⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    have hfa := h a (Finset.mem_insert_self _ _)
    refine ⟨min d (f a),lt_min hd hfa,fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hD x hx)

private theorem localWindowSeparation_gap_shrink (M : ℕ) (r δ c d e : ℝ)
    (hd : d≤δ) (he : e≤c) (h : localWindowSeparation M r δ c) :
    localWindowSeparation M r d e := by
  refine ⟨(localWindowSeparation_shrink M r δ c d hd h).1,fun m hm hn t ht => ?_⟩
  exact he.trans (h.2 m hm hn t (ht.trans hd))

/-- Finite sets of interior centers possess a common disjoint positive-radius
family of separated windows, all contained strictly in the ambient interval. -/
theorem finite_center_windows (M : ℕ) (S : Finset ℝ) (a b : ℝ)
    (hS : ∀ r∈S, r∈Ioo a b) :
    ∃ δ c : ℝ, 0<δ ∧ 0<c ∧
      (∀ r∈S, localWindowSeparation M r δ c) ∧
      (∀ r∈S, a<r-δ ∧ r+δ<b) ∧
      Set.PairwiseDisjoint (↑S : Set ℝ) (fun r => Ioc (r-δ) (r+δ)) := by
  classical
  choose d e hd he hsep using (localWindowSeparation_exists M)
  obtain ⟨D,hD,hDb⟩ := finite_positive_lower S d (fun r _ => hd r)
  obtain ⟨E,hE,hEb⟩ := finite_positive_lower S e (fun r _ => he r)
  obtain ⟨B,hB,hBb⟩ := finite_positive_lower S (fun r => min (r-a) (b-r))
    (fun r hr => lt_min (sub_pos.mpr (hS r hr).1) (sub_pos.mpr (hS r hr).2))
  let P := (S.product S).filter (fun z => z.1≠z.2)
  obtain ⟨A,hA,hAb⟩ := finite_positive_lower P (fun z => |z.1-z.2|) (by
    intro z hz
    exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hz).2))
  let δ := min D (min (B/2) (A/3))
  have hδ : 0<δ := lt_min hD (lt_min (by linarith) (by linarith))
  have hδD : δ≤D := min_le_left _ _
  have hδB : δ≤B/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδA : δ≤A/3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,E,hδ,hE,?_,?_,?_⟩
  · intro r hr
    exact localWindowSeparation_gap_shrink M r (d r) (e r) δ E
      (hδD.trans (hDb r hr)) (hEb r hr) (hsep r)
  · intro r hr
    have h1 := (hBb r hr).trans (min_le_left _ _)
    have h2 := (hBb r hr).trans (min_le_right _ _)
    constructor <;> linarith
  · intro r hr s hs hrs
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' := hAb (r,s) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr,hs⟩,hrs⟩)
    change A≤|r-s| at hx'
    rcases le_total r s with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hx'
      have hr1 := hx.2
      have hs1 := hy.1
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hx'
      have hr1 := hx.1
      have hs1 := hy.2
      linarith

/-- For any compact real set with no prefix resonances, all its finitely many
circle gaps have a uniform positive lower bound. -/
theorem compact_nonresonant_gap (M : ℕ) (K : Set ℝ) (hK : IsCompact K)
    (h : ∀ x∈K, ∀ m<M, ¬modeResonant m x) :
    ∃ κ : ℝ, 0<κ ∧ ∀ x∈K, ∀ m<M, κ≤circleGap (((m:ℝ)+1)*x) := by
  by_cases hne : K.Nonempty
  · have hmode (m : ℕ) (hm : m∈Finset.range M) :
        ∃ c : ℝ, 0<c ∧ ∀ x∈K, c≤circleGap (((m:ℝ)+1)*x) := by
      let f : ℝ → ℝ := fun x => |Real.sin (Real.pi*(((m:ℝ)+1)*x))|
      have hf : Continuous f := by dsimp [f]; fun_prop
      obtain ⟨r,hr,hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
      have hpos : 0<f r := abs_pos.mpr (fun hh => h r hr m (Finset.mem_range.mp hm) ((modeResonant_iff_sin_zero m r).2 hh))
      refine ⟨f r/Real.pi,by positivity,fun x hx => ?_⟩
      apply (div_le_iff₀ Real.pi_pos).2
      have hs := Real.sin_le (mul_nonneg Real.pi_pos.le (circleGap_bounds (((m:ℝ)+1)*x)).1)
      rw [← abs_sin_eq_sin_circleGap] at hs
      exact (hmin hx).trans (by simpa only [f,mul_comm] using hs)
    choose c hcpos hcb using hmode
    choose d hdpos hdb using (fun m : ℕ => if hm : m∈Finset.range M then
      show ∃ z : ℝ, 0<z ∧ (m∈Finset.range M → ∀ x∈K, z≤circleGap (((m:ℝ)+1)*x)) from
        ⟨c m hm,hcpos m hm,fun _ => hcb m hm⟩
      else ⟨1,by norm_num,fun h => (hm h).elim⟩)
    obtain ⟨κ,hκ,hκb⟩ := finite_positive_lower (Finset.range M) d (fun m _ => hdpos m)
    exact ⟨κ,hκ,fun x hx m hm => (hκb m (Finset.mem_range.mpr hm)).trans (hdb m (Finset.mem_range.mpr hm) x hx)⟩
  · refine ⟨1,by norm_num,fun x hx => (hne ⟨x,hx⟩).elim⟩

/-- Finite exact list of all resonances from the first M integer modes inside
the given compact interval. -/
noncomputable def prefixResonantCenters (M : ℕ) (a b : ℝ) : Finset ℝ := by
  classical
  exact ((Finset.range M).biUnion fun m =>
    (Finset.Icc (⌊((m:ℝ)+1)*a⌋ : ℤ) ⌈((m:ℝ)+1)*b⌉).image
      (fun k : ℤ => (k:ℝ)/((m:ℝ)+1))).filter (fun r => r∈Icc a b)

theorem mem_prefixResonantCenters (M : ℕ) (a b r : ℝ) :
    r∈prefixResonantCenters M a b ↔ r∈Icc a b ∧ ∃ m<M, modeResonant m r := by
  classical
  unfold prefixResonantCenters
  simp only [Finset.mem_filter,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨m,hm,k,_,hk⟩,hr⟩
    exact ⟨hr,m,hm,⟨k,by rw [← hk]; field_simp⟩⟩
  · rintro ⟨hr,m,hm,k,hk⟩
    have hpos : 0 < ((m:ℝ)+1) := by positivity
    have hka : ((m:ℝ)+1)*a ≤ (k:ℝ) := by
      rw [hk]; exact mul_le_mul_of_nonneg_left hr.1 hpos.le
    have hkb : (k:ℝ) ≤ ((m:ℝ)+1)*b := by
      rw [hk]; exact mul_le_mul_of_nonneg_left hr.2 hpos.le
    refine ⟨⟨m,hm,k,⟨?_,?_⟩,?_⟩,hr⟩
    · exact Int.cast_le.mp ((Int.floor_le _).trans hka)
    · exact Int.cast_le.mp (hkb.trans (Int.le_ceil _))
    · rw [hk]; field_simp

/-- Actual finite mode partition: on an interval with nonresonant endpoints,
all centers have separated disjoint windows and remaining gaps are uniformly
positive. -/
theorem prefixResonantCenters_partition (M : ℕ) (a b : ℝ)
    (ha : ∀ m<M, ¬modeResonant m a) (hb : ∀ m<M, ¬modeResonant m b) :
    ∃ δ c κ : ℝ, 0<δ ∧ 0<c ∧ 0<κ ∧
      (∀ r∈prefixResonantCenters M a b, localWindowSeparation M r δ c) ∧
      (∀ r∈prefixResonantCenters M a b, Ioc (r-δ) (r+δ) ⊆ Ioc a b) ∧
      Set.PairwiseDisjoint (↑(prefixResonantCenters M a b) : Set ℝ) (fun r => Ioc (r-δ) (r+δ)) ∧
      (∀ x∈Ioc a b \ (⋃ r∈prefixResonantCenters M a b, Ioc (r-δ) (r+δ)),
         ∀ m<M, κ≤circleGap (((m:ℝ)+1)*x)) := by
  let S := prefixResonantCenters M a b
  have hS : ∀ r∈S, r∈Ioo a b := by
    intro r hr
    obtain ⟨hr',m,hm,hrm⟩ := (mem_prefixResonantCenters M a b r).mp hr
    constructor
    · exact lt_of_le_of_ne hr'.1 (fun he => ha m hm (he.symm ▸ hrm))
    · exact lt_of_le_of_ne hr'.2 (fun he => hb m hm (he ▸ hrm))
  obtain ⟨δ,c,hδ,hc,hsep,hIn,hdisj⟩ := finite_center_windows M S a b hS
  let U := ⋃ r∈S, Ioo (r-δ) (r+δ)
  let K := Icc a b \ U
  have hU : IsOpen U := isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isOpen_Ioo))
  have hK : IsCompact K := isCompact_Icc.diff hU
  have hnr : ∀ x∈K, ∀ m<M, ¬modeResonant m x := by
    intro x hx m hm hr
    have hxS : x∈S := (mem_prefixResonantCenters M a b x).mpr ⟨hx.1,m,hm,hr⟩
    have hxU : x∈U := mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hxS,⟨by linarith,by linarith⟩⟩⟩
    exact hx.2 hxU
  obtain ⟨κ,hκ,hgap⟩ := compact_nonresonant_gap M K hK hnr
  refine ⟨δ,c,κ,hδ,hc,hκ,hsep,?_,hdisj,?_⟩
  · intro r hr x hx
    exact ⟨(hIn r hr).1.trans hx.1,hx.2.trans (hIn r hr).2.le⟩
  · intro x hx m hm
    apply hgap x _ m hm
    refine ⟨⟨hx.1.1.le,hx.1.2⟩,fun hU' => hx.2 ?_⟩
    rcases mem_iUnion.mp hU' with ⟨r,hr⟩
    rcases mem_iUnion.mp hr with ⟨hrS,hxR⟩
    exact mem_iUnion.mpr ⟨r,mem_iUnion.mpr ⟨hrS,⟨hxR.1,hxR.2.le⟩⟩⟩

#print axioms mem_prefixResonantCenters
#print axioms prefixResonantCenters_partition
#print axioms finite_center_windows
#print axioms compact_nonresonant_gap
end SineSquareTail
