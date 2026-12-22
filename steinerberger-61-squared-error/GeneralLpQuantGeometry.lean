/- SPDX-License-Identifier: MIT -/
import GeneralLpRatBridge
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

/-- One integer realizes the exact circle gap. -/
theorem circleGap_nearest_int (x : ℝ) : ∃ k : ℤ, circleGap x=|x-(k:ℝ)| := by
  unfold circleGap
  have h0 := Int.fract_nonneg x
  have h1 := (Int.fract_lt_one x).le
  by_cases h : Int.fract x≤1-Int.fract x
  · refine ⟨⌊x⌋,?_⟩
    rw [min_eq_left h,Int.fract,abs_of_nonneg]
    exact sub_nonneg.mpr (Int.floor_le x)
  · refine ⟨⌊x⌋+1,?_⟩
    rw [min_eq_right (le_of_not_ge h),Int.fract]
    push_cast
    rw [abs_of_nonpos (by linarith [Int.lt_floor_add_one x])]
    ring

/-- A nonzero numerator difference of two fractions provides an exact lower
bound on the real distance. -/
theorem rational_int_distance_lower (q : ℚ) (k : ℤ) (h : (q:ℝ)≠(k:ℝ)) :
    1/(q.den:ℝ)≤ |(q:ℝ)-(k:ℝ)| := by
  have hd : 0<(q.den:ℝ) := by exact_mod_cast Rat.den_pos q
  have he : (q:ℝ)-(k:ℝ)=((q.num-k*(q.den:ℤ):ℤ):ℝ)/(q.den:ℝ) := by
    rw [Rat.cast_def]
    push_cast
    field_simp
  have hn : q.num-k*(q.den:ℤ)≠0 := by
    intro hn
    apply h
    rw [← sub_eq_zero,he,hn]
    simp
  have hnabs : (1:ℝ)≤ |((q.num-k*(q.den:ℤ):ℤ):ℝ)| := by
    have hh : 0 < |q.num-k*(q.den:ℤ)| := abs_pos.mpr hn
    exact_mod_cast (show (1:ℤ)≤ |q.num-k*(q.den:ℤ)| by omega)
  rw [he,abs_div,abs_of_pos hd]
  exact div_le_div_of_nonneg_right hnabs hd.le

theorem rational_pair_distance_lower (r s : ℚ) (h : r≠s) :
    1/((r.den:ℝ)*(s.den:ℝ))≤ |(r:ℝ)-(s:ℝ)| := by
  have hr : 0<(r.den:ℝ) := by exact_mod_cast Rat.den_pos r
  have hs : 0<(s.den:ℝ) := by exact_mod_cast Rat.den_pos s
  have he : (r:ℝ)-(s:ℝ)=((r.num*(s.den:ℤ)-s.num*(r.den:ℤ):ℤ):ℝ)/
      ((r.den:ℝ)*(s.den:ℝ)) := by
    rw [Rat.cast_def,Rat.cast_def]
    push_cast
    field_simp
  have hn : r.num*(s.den:ℤ)-s.num*(r.den:ℤ)≠0 := by
    intro hn
    apply h
    apply Rat.cast_injective (α:=ℝ)
    rw [← sub_eq_zero,he,hn]
    simp
  have hnabs : (1:ℝ)≤ |((r.num*(s.den:ℤ)-s.num*(r.den:ℤ):ℤ):ℝ)| := by
    have hh : 0 < |r.num*(s.den:ℤ)-s.num*(r.den:ℤ)| := abs_pos.mpr hn
    exact_mod_cast (show (1:ℤ)≤ |r.num*(s.den:ℤ)-s.num*(r.den:ℤ)| by omega)
  rw [he,abs_div,abs_of_pos (mul_pos hr hs)]
  exact div_le_div_of_nonneg_right hnabs (mul_nonneg hr.le hs.le)

/-- Positive rational with denominator bounded by M lies at least 1/M from zero. -/
theorem rationalCycleReal_lower (M : ℕ) (_hM : 0<M) (r : RationalCyclePoint)
    (hr : r.1.den≤M) : 1/(M:ℝ)≤rationalCycleReal r := by
  have hd : 0<(r.1.den:ℝ) := by exact_mod_cast Rat.den_pos r.1
  have hnum : (1:ℝ)≤(r.1.num:ℝ) := by
    have h := Rat.num_pos.mpr r.2.1
    exact_mod_cast (show (1:ℤ)≤r.1.num by omega)
  unfold rationalCycleReal
  rw [Rat.cast_def]
  exact (one_div_le_one_div_of_le hd (by exact_mod_cast hr)).trans (div_le_div_of_nonneg_right hnum hd.le)

/-- Every actual finite-cycle center has reduced denominator at most M. -/
theorem prefix_resonantCycle_center_den (M : ℕ) (x : ℝ)
    (hx : x∈prefixResonantCenters M (prefixCycleShift M) (prefixCycleShift M+1)) :
    ∃ r : RationalCyclePoint, rationalCycleReal r=x ∧ r.1.den≤M := by
  obtain ⟨r,hr⟩ := prefix_resonantCycle_center_rational M x hx
  obtain ⟨_,m,hm,hres⟩ := (mem_prefixResonantCenters_cycle M x).mp hx
  have hd := (modeResonant_rat_iff m r.1).mp (show modeResonant m (rationalCycleReal r) by simpa only [hr] using hres)
  exact ⟨r,hr,(Nat.le_of_dvd (Nat.succ_pos m) hd).trans (Nat.succ_le_of_lt hm)⟩

theorem prefix_resonantCycle_center_distance (M : ℕ) (x z : ℝ)
    (hx : x∈prefixResonantCenters M (prefixCycleShift M) (prefixCycleShift M+1))
    (hz : z∈prefixResonantCenters M (prefixCycleShift M) (prefixCycleShift M+1))
    (h : x≠z) :
    1/(M:ℝ)^2≤ |x-z| := by
  obtain ⟨r,hr,hrd⟩ := prefix_resonantCycle_center_den M x hx
  obtain ⟨s,hs,hsd⟩ := prefix_resonantCycle_center_den M z hz
  have hrs : r.1≠s.1 := fun he => h (by rw [← hr,← hs]; exact congrArg (fun q : ℚ => (q:ℝ)) he)
  have hdpos : 0<(r.1.den:ℝ)*(s.1.den:ℝ) := by positivity
  have hd : (r.1.den:ℝ)*(s.1.den:ℝ)≤(M:ℝ)^2 := by
    rw [pow_two]
    exact mul_le_mul (by exact_mod_cast hrd) (by exact_mod_cast hsd) (by positivity) (by positivity)
  rw [← hr,← hs]
  exact (one_div_le_one_div_of_le hdpos hd).trans (rational_pair_distance_lower r.1 s.1 hrs)

theorem rational_nonresonant_mode_distance_lower (M m : ℕ)
    (r : RationalCyclePoint) (hr : r.1.den≤M) (hnr : ¬modeResonant m (rationalCycleReal r)) (k : ℤ) :
    1/(M:ℝ)≤ |((m:ℝ)+1)*rationalCycleReal r-(k:ℝ)| := by
  let q : ℚ := ((m:ℚ)+1)*r.1
  have hdvd : q.den ∣ r.1.den := by
    have h := Rat.mul_den_dvd ((m:ℚ)+1) r.1
    have hd : (((m:ℚ)+1):ℚ).den=1 := by
      rw [← Nat.cast_add_one]
      exact Rat.den_natCast _
    simpa only [q,hd,one_mul] using h
  have hden := (Nat.le_of_dvd (Rat.den_pos r.1) hdvd).trans hr
  have hq : (q:ℝ)=((m:ℝ)+1)*rationalCycleReal r := by
    simp [q,rationalCycleReal]
  have hneq : (q:ℝ)≠(k:ℝ) := by
    intro he
    apply hnr
    exact ⟨k,by rw [← hq,he]⟩
  rw [← hq]
  exact (one_div_le_one_div_of_le (by exact_mod_cast Rat.den_pos q) (by exact_mod_cast hden)).trans
    (rational_int_distance_lower q k hneq)

theorem rational_nonresonant_mode_gap_lower (M m : ℕ)
    (r : RationalCyclePoint) (hr : r.1.den≤M) (hnr : ¬modeResonant m (rationalCycleReal r)) :
    1/(M:ℝ)≤circleGap (((m:ℝ)+1)*rationalCycleReal r) := by
  obtain ⟨k,hk⟩ := circleGap_nearest_int (((m:ℝ)+1)*rationalCycleReal r)
  rw [hk]
  exact rational_nonresonant_mode_distance_lower M m r hr hnr k

def quantitativeWindowRadius (M : ℕ) : ℝ := 1/(8*(M:ℝ)^2)
def quantitativeWindowGap (M : ℕ) : ℝ := 1/(2*(M:ℝ))

theorem quantitativeWindowRadius_pos (M : ℕ) (hM : 0<M) : 0<quantitativeWindowRadius M := by
  unfold quantitativeWindowRadius
  positivity

theorem quantitativeWindowGap_pos (M : ℕ) (hM : 0<M) : 0<quantitativeWindowGap M := by
  unfold quantitativeWindowGap
  positivity

theorem quantitativeWindowRadius_le_gap (M : ℕ) (hM : 0<M) :
    quantitativeWindowRadius M≤quantitativeWindowGap M := by
  unfold quantitativeWindowRadius quantitativeWindowGap
  have hM1 : (1:ℝ)≤M := by exact_mod_cast hM
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- Explicit positive windows and nonresonant gap at rational finite centers. -/
theorem prefix_resonantCycle_quantitative_separation (M : ℕ) (hM : 0<M) (x : ℝ)
    (hx : x∈prefixResonantCenters M (prefixCycleShift M) (prefixCycleShift M+1)) :
    localWindowSeparation M x (quantitativeWindowRadius M) (quantitativeWindowGap M) := by
  have hM0 : 0<(M:ℝ) := Nat.cast_pos.mpr hM
  have hM1 : (1:ℝ)≤M := by exact_mod_cast hM
  have hδ0 := quantitativeWindowRadius_pos M hM
  have hδM : (M:ℝ)*quantitativeWindowRadius M=1/(8*(M:ℝ)) := by
    unfold quantitativeWindowRadius
    field_simp
  obtain ⟨r,hr,hrd⟩ := prefix_resonantCycle_center_den M x hx
  refine ⟨fun m hm => ?_,fun m hm hnr t ht => ?_⟩
  · have hma : (m:ℝ)+1≤(M:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
    calc
      _ ≤ (M:ℝ)*quantitativeWindowRadius M := mul_le_mul_of_nonneg_right hma hδ0.le
      _ = 1/(8*(M:ℝ)) := hδM
      _ ≤ _ := by
        apply (div_le_iff₀ (by positivity)).2
        linarith
  · have hma : (m:ℝ)+1≤(M:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
    have hm0 : 0<(m:ℝ)+1 := by positivity
    have hnrr : ¬modeResonant m (rationalCycleReal r) := by simpa only [hr] using hnr
    obtain ⟨k,hk⟩ := circleGap_nearest_int (((m:ℝ)+1)*(x+t))
    have hbase := rational_nonresonant_mode_distance_lower M m r hrd hnrr k
    rw [hr] at hbase
    have htri : |((m:ℝ)+1)*x-(k:ℝ)|≤ |((m:ℝ)+1)*(x+t)-(k:ℝ)|+|((m:ℝ)+1)*t| := by
      rw [show ((m:ℝ)+1)*x-(k:ℝ)=(((m:ℝ)+1)*(x+t)-(k:ℝ))-((m:ℝ)+1)*t by ring]
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (((m:ℝ)+1)*(x+t)-(k:ℝ)) (-(((m:ℝ)+1)*t))
    have htM : |((m:ℝ)+1)*t|≤1/(8*(M:ℝ)) := by
      rw [abs_mul,abs_of_pos hm0]
      exact (mul_le_mul hma ht (abs_nonneg _) hM0.le).trans_eq hδM
    unfold quantitativeWindowGap
    rw [hk]
    have hnum : 1/(2*(M:ℝ))+1/(8*(M:ℝ))≤1/(M:ℝ) := by
      field_simp
      linarith
    linarith [hbase.trans htri]

theorem prefix_resonantCycle_quantitative_inside (M : ℕ) (hM : 0<M) (x : ℝ)
    (hx : x∈prefixResonantCenters M (prefixCycleShift M) (prefixCycleShift M+1)) :
    prefixCycleShift M < x-quantitativeWindowRadius M ∧
    x+quantitativeWindowRadius M < prefixCycleShift M+1 := by
  obtain ⟨r,hr,hrd⟩ := prefix_resonantCycle_center_den M x hx
  have hx1 := (rationalCycleReal_mem r).2
  rw [hr] at hx1
  have hxmin := rationalCycleReal_lower M hM r hrd
  rw [hr] at hxmin
  have hM0 : 0<(M:ℝ) := Nat.cast_pos.mpr hM
  have hM1 : (1:ℝ)≤M := by exact_mod_cast hM
  have ha : prefixCycleShift M≤1/(2*(M:ℝ)) := by
    unfold prefixCycleShift
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hδ : quantitativeWindowRadius M≤1/(8*(M:ℝ)) := by
    unfold quantitativeWindowRadius
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hleft : 1/(2*(M:ℝ))+1/(8*(M:ℝ))<1/(M:ℝ) := by
    field_simp
    nlinarith
  have hright : quantitativeWindowRadius M<prefixCycleShift M := by
    unfold quantitativeWindowRadius prefixCycleShift
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  exact ⟨by linarith,by linarith⟩

theorem prefix_resonantCycle_quantitative_disjoint (M : ℕ) (hM : 0<M) :
    Set.PairwiseDisjoint
      (↑(prefixResonantCenters M (prefixCycleShift M) (prefixCycleShift M+1)) : Set ℝ)
      (fun r => Ioc (r-quantitativeWindowRadius M) (r+quantitativeWindowRadius M)) := by
  intro r hr s hs hrs
  have hdist := prefix_resonantCycle_center_distance M r s hr hs hrs
  have hM0 : 0<(M:ℝ) := Nat.cast_pos.mpr hM
  have hwide : 2*quantitativeWindowRadius M<1/(M:ℝ)^2 := by
    unfold quantitativeWindowRadius
    field_simp
    nlinarith
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases le_total r s with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hdist
    have hr' := hx.2
    have hs' := hy.1
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hdist
    have hr' := hx.1
    have hs' := hy.2
    linarith

/-- Exact gap off all rational windows on the shifted interval. -/
theorem prefix_resonantCycle_quantitative_outer_gap (M : ℕ) (hM : 0<M) (x : ℝ)
    (hx : x∈Ioc (prefixCycleShift M) (prefixCycleShift M+1) \
      (⋃ r∈prefixResonantCenters M (prefixCycleShift M) (prefixCycleShift M+1),
        Ioc (r-quantitativeWindowRadius M) (r+quantitativeWindowRadius M))) :
    ∀ m<M, quantitativeWindowRadius M≤circleGap (((m:ℝ)+1)*x) := by
  intro m hm
  have hM0 : 0<(M:ℝ) := Nat.cast_pos.mpr hM
  have hM1 : (1:ℝ)≤M := by exact_mod_cast hM
  have hm0 : 0<(m:ℝ)+1 := by positivity
  have hm1 : (1:ℝ)≤(m:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hma : (m:ℝ)+1≤(M:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
  obtain ⟨k,hk⟩ := circleGap_nearest_int (((m:ℝ)+1)*x)
  let r : ℝ := (k:ℝ)/((m:ℝ)+1)
  have hr : ((m:ℝ)+1)*r=(k:ℝ) := by dsimp [r]; field_simp
  have hδa : quantitativeWindowRadius M < prefixCycleShift M := by
    unfold quantitativeWindowRadius prefixCycleShift
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  have ha : prefixCycleShift M≤1/(2*(M:ℝ)) := by
    unfold prefixCycleShift
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hδ : quantitativeWindowRadius M≤1/(8*(M:ℝ)) := by
    unfold quantitativeWindowRadius
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hdist : quantitativeWindowRadius M≤ |x-r| := by
    by_cases hr0 : r≤0
    · have hxa := hx.1.1
      rw [abs_of_nonneg (by linarith [prefixCycleShift_pos M])]
      linarith
    · by_cases hr1 : r≤1
      · have hrS : r∈prefixResonantCenters M (prefixCycleShift M) (prefixCycleShift M+1) :=
          (mem_prefixResonantCenters_cycle M r).mpr
            ⟨⟨lt_of_not_ge hr0,hr1⟩,m,hm,⟨k,hr.symm⟩⟩
        by_contra! hh
        have h1 : x∈Ioc (r-quantitativeWindowRadius M) (r+quantitativeWindowRadius M) := by
          rw [abs_lt] at hh
          exact ⟨by linarith,by linarith⟩
        exact hx.2 (mem_iUnion.mpr ⟨r,mem_iUnion.mpr ⟨hrS,h1⟩⟩)
      · have hkr : (m:ℝ)+1 < (k:ℝ) := by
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
        have hnum : 1/(2*(M:ℝ))+1/(8*(M:ℝ))≤1/(M:ℝ) := by field_simp; linarith
        rw [abs_of_nonpos (by linarith [quantitativeWindowRadius_pos M hM])]
        linarith
  rw [hk,← hr,← mul_sub,abs_mul,abs_of_pos hm0]
  exact hdist.trans (le_mul_of_one_le_left (abs_nonneg _) hm1)

/-- Every prefix resonance belongs to the obvious finite union of equally
spaced grids, giving the required quadratic cardinality bound. -/
theorem prefix_resonantCycle_card_le_square (M : ℕ) :
    (prefixResonantCenters M (prefixCycleShift M) (prefixCycleShift M+1)).card≤M^2 := by
  classical
  let A : ℕ→Finset ℝ := fun m => (Finset.range (m+1)).image (fun i : ℕ => ((i:ℝ)+1)/((m:ℝ)+1))
  let U := (Finset.range M).biUnion A
  have hsub : prefixResonantCenters M (prefixCycleShift M) (prefixCycleShift M+1)⊆U := by
    intro r hr
    obtain ⟨hr',m,hm,k,hk⟩ := (mem_prefixResonantCenters_cycle M r).mp hr
    have hm0 : 0<(m:ℝ)+1 := by positivity
    have hk0 : 0<(k:ℝ) := by rw [hk]; exact mul_pos hm0 hr'.1
    have hki : 0<k := by exact_mod_cast hk0
    have hkle : (k:ℝ)≤(m:ℝ)+1 := by rw [hk]; nlinarith [mul_le_mul_of_nonneg_left hr'.2 hm0.le]
    have hkile : k≤(m:ℤ)+1 := by exact_mod_cast hkle
    let i := k.toNat-1
    have hi : i+1=k.toNat := by
      dsimp [i]
      have hkpos : 0<k.toNat := by omega
      omega
    have hik : ((i:ℕ):ℤ)+1=k := by
      have hh := congrArg (fun a : ℕ => (a:ℤ)) hi
      simpa only [Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg hki.le] using hh
    have him : i<m+1 := by omega
    refine Finset.mem_biUnion.mpr ⟨m,Finset.mem_range.mpr hm,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr him,?_⟩⟩
    apply (div_eq_iff hm0.ne').2
    rw [mul_comm,← hk]
    exact_mod_cast hik
  apply (Finset.card_le_card hsub).trans
  calc
    U.card ≤ ∑ m∈Finset.range M,(A m).card := Finset.card_biUnion_le
    _ ≤ ∑ _m∈Finset.range M,M := Finset.sum_le_sum fun m hm =>
      Finset.card_image_le.trans (by simpa only [Finset.card_range] using Nat.succ_le_of_lt (Finset.mem_range.mp hm))
    _ = _ := by simp [pow_two]

#print axioms prefix_resonantCycle_card_le_square
#print axioms circleGap_nearest_int
#print axioms prefix_resonantCycle_quantitative_separation
#print axioms prefix_resonantCycle_quantitative_inside
#print axioms prefix_resonantCycle_quantitative_disjoint
#print axioms prefix_resonantCycle_quantitative_outer_gap
#print axioms prefix_resonantCycle_center_distance
#print axioms rational_nonresonant_mode_gap_lower
end SineSquareTail
