/- SPDX-License-Identifier: MIT -/
import QuarticFiniteDenominatorPhase
import NormalizedQuarticTruncatedCorrection
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped BigOperators Topology
namespace SineResonance
open SineSquareTail SingleModeSuperquadratic Stein61 Stein61Rate NormalizedQuarticGap QuarticProfiniteTransfer

def canonicalGridB (M : ℕ) (r : ℝ) : ℝ :=
  truncatedB M (gridDenom (modulus M) r)

def canonicalGridD2 (M : ℕ) (r : ℝ) : ℝ :=
  truncatedD2 M (gridDenom (modulus M) r) (gridNumer (modulus M) r)

def canonicalGridTail (M : ℕ) : Finset ℝ :=
  (rationalGrid (modulus M)).filter (fun r=>7≤gridDenom (modulus M) r)

def canonicalGridMtotal (M : ℕ) : ℝ :=
  gridTotalAtomMass (sharpPositivePrefix M) sharpFourierWeight (modulus M) 4

def canonicalGridAtomProb (M : ℕ) (r : ℝ) : ℝ :=
  finiteGridAtomProbability (sharpPositivePrefix M) sharpFourierWeight (modulus M) r

def canonicalGridOtail (M : ℕ) : ℝ :=
  ∑ r∈(rationalGrid (modulus M)).erase 0,
    gridAtomMass (sharpPositivePrefix M) sharpFourierWeight (modulus M) 4 r

theorem finiteDenominatorAggregate_eq (M N : ℕ) (b : ℕ→ℝ) (hzero:∀ q>M,b q=0) :
    (∑ q∈Finset.Icc N M,(Nat.totient q:ℝ)*b q) = denominatorAggregate b N := by
  unfold denominatorAggregate
  rw [show Finset.Icc N M=Finset.Ico N (M+1) by ext q; simp,
    Finset.sum_Ico_eq_sum_range]
  rw [tsum_eq_sum (s:=Finset.range (M+1-N)) (fun k hk=>by
    have hk' : M+1-N≤k := by simpa only [Finset.mem_range,not_lt] using hk
    rw [hzero _ (by omega),mul_zero])]
  apply sum_congr rfl
  intro k hk
  rw [Nat.add_comm]

theorem gridDenom_sum_filter_canonical (M N : ℕ) (hN:1≤N) (F : ℕ→ℝ)
    (hzero:∀ q>M,F q=0) :
    (∑ r∈(rationalGrid (modulus M)).filter (fun r=>N≤gridDenom (modulus M) r),
      F (gridDenom (modulus M) r)) = denominatorAggregate F N := by
  rw [Finset.sum_filter]
  have h := gridDenom_sum_canonical M (fun q=>if N≤q then F q else 0)
    (fun q hq=>by simp [hzero q hq])
  rw [h]
  simp_rw [mul_ite,mul_zero,←Finset.sum_filter]
  have he : (Finset.Icc 1 M).filter (fun q=>N≤q)=Finset.Icc N M := by
    ext q
    simp
    omega
  rw [he,finiteDenominatorAggregate_eq M N F hzero]

theorem canonicalGridBtotal_bounds (M : ℕ) :
    0≤(∑ r∈rationalGrid (modulus M),canonicalGridB M r) ∧
    (∑ r∈rationalGrid (modulus M),canonicalGridB M r)≤Bbar := by
  unfold canonicalGridB
  have hs : (∑ r∈(rationalGrid (modulus M)).filter (fun r=>2≤gridDenom (modulus M) r),
      truncatedB M (gridDenom (modulus M) r)) =
      ∑ r∈rationalGrid (modulus M),truncatedB M (gridDenom (modulus M) r) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r hr hnr
    have hq := gridDenom_pos (modulus M) (modulus_pos M) r
    have hnot : ¬2≤gridDenom (modulus M) r := fun hh=>hnr (mem_filter.mpr ⟨hr,hh⟩)
    rw [show gridDenom (modulus M) r=1 by omega,truncatedB_one]
  rw [←hs,gridDenom_sum_filter_canonical M 2 (by decide) (truncatedB M) (truncatedB_zero M)]
  have h := denominator_Bbar (truncatedB M) (fun q hq=>truncatedB_nonneg M q (by omega))
    (fun q hq=>truncatedB_upper M q (by omega))
  exact ⟨tsum_nonneg (fun k=>mul_nonneg (by positivity) (truncatedB_nonneg M _ (by omega))),h.2⟩

theorem canonicalGridTtail_bounds (M : ℕ) :
    0≤(∑ r∈canonicalGridTail M,canonicalGridB M r) ∧
    (∑ r∈canonicalGridTail M,canonicalGridB M r)≤Tbar := by
  unfold canonicalGridTail canonicalGridB
  rw [gridDenom_sum_filter_canonical M 7 (by decide) (truncatedB M) (truncatedB_zero M)]
  have h := denominator_Tbar (truncatedB M) (fun q hq=>truncatedB_nonneg M q (by omega))
    (fun q hq=>truncatedB_upper M q (by omega))
  exact ⟨tsum_nonneg (fun k=>mul_nonneg (by positivity) (truncatedB_nonneg M _ (by omega))),h.2⟩

theorem canonicalGridOtail_eq (M : ℕ) : canonicalGridOtail M=denominatorAggregate (truncatedM M) 2 := by
  let Q := modulus M
  have hQ := modulus_pos M
  have he : (rationalGrid Q).erase 0=(rationalGrid Q).filter (fun r=>2≤gridDenom Q r) := by
    ext r
    simp only [mem_erase,mem_filter]
    constructor
    · intro hr
      have hq := gridDenom_pos Q hQ r
      have hn : gridDenom Q r≠1 := fun hh=>hr.1 ((gridDenom_eq_one_iff_zero Q hQ r hr.2).1 hh)
      exact ⟨hr.2,by omega⟩
    · intro hr
      exact ⟨fun hh=>by rw [hh,(grid_zero_mem_and_den Q hQ).2.1] at hr; omega,hr.1⟩
  unfold canonicalGridOtail
  change ∑ r∈(rationalGrid Q).erase 0,gridAtomMass (sharpPositivePrefix M) sharpFourierWeight Q 4 r=_
  rw [he]
  simp_rw [←truncatedM_grid_eq M Q hQ]
  exact gridDenom_sum_filter_canonical M 2 (by decide) (truncatedM M) (truncatedM_zero M)

theorem canonicalGridOtail_bounds (M : ℕ) :
    0≤canonicalGridOtail M ∧ canonicalGridOtail M≤Obar := by
  rw [canonicalGridOtail_eq]
  have h := denominator_Obar (truncatedM M) (fun q _=>truncatedM_nonneg M q)
    (fun q hq=>truncatedM_upper M q (by omega))
  exact ⟨tsum_nonneg (fun k=>mul_nonneg (by positivity) (truncatedM_nonneg M _)),h.2⟩

theorem canonicalGridMtotal_eq (M : ℕ) :
    canonicalGridMtotal M=truncatedM M 1+canonicalGridOtail M := by
  let Q := modulus M
  have h0 := grid_zero_mem_and_den Q (modulus_pos M)
  unfold canonicalGridMtotal gridTotalAtomMass canonicalGridOtail
  change (∑ r∈rationalGrid Q,gridAtomMass (sharpPositivePrefix M) sharpFourierWeight Q 4 r)=_
  rw [←Finset.sum_erase_add _ _ h0.1]
  rw [←truncatedM_grid_eq M Q (modulus_pos M) 0]
  have hq : gridReducedDenom Q (gridRootIndex Q 0)=1 := h0.2.1
  rw [hq]
  ring

theorem canonicalGridMtotal_upper (M : ℕ) : canonicalGridMtotal M≤Mbar := by
  rw [canonicalGridMtotal_eq]
  have h := truncatedM_upper M 1 (by decide)
  norm_num at h
  have hw:=W1_bounds.2.le
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (qWeightMass_pos 1 (by decide)).le hw 4)
    (by norm_num : (0:ℝ)≤13/2)
  unfold Mbar
  linarith [(canonicalGridOtail_bounds M).2]

theorem canonicalGridMtotal_eventual_bounds :
    ∀ᶠ M in atTop, (3/8:ℝ)<canonicalGridMtotal M ∧ canonicalGridMtotal M≤Mbar := by
  filter_upwards [truncatedM_one_eventually_lower] with M hM
  refine ⟨?_,canonicalGridMtotal_upper M⟩
  rw [canonicalGridMtotal_eq]
  linarith [(canonicalGridOtail_bounds M).1]

theorem canonicalGridAtomProb_nonneg (M : ℕ) (hM:0<canonicalGridMtotal M) (r : ℝ) :
    0≤canonicalGridAtomProb M r := by
  unfold canonicalGridAtomProb finiteGridAtomProbability
  apply div_nonneg _ hM.le
  rw [←truncatedM_grid_eq M (modulus M) (modulus_pos M) r]
  exact truncatedM_nonneg M _

theorem canonicalGridAtomProb_sum (M : ℕ) (hM:0<canonicalGridMtotal M) :
    (∑ r∈rationalGrid (modulus M),canonicalGridAtomProb M r)=1 := by
  unfold canonicalGridAtomProb finiteGridAtomProbability
  rw [←Finset.sum_div]
  change canonicalGridMtotal M/canonicalGridMtotal M=1
  exact div_self hM.ne'

theorem canonicalGrid_originMean_bounds (M : ℕ) (hM:(3/8:ℝ)<canonicalGridMtotal M) :
    0≤originMean (rationalGrid (modulus M)) (canonicalGridAtomProb M) ∧
      originMean (rationalGrid (modulus M)) (canonicalGridAtomProb M)≤Ebar := by
  have hM0 : 0<canonicalGridMtotal M := by linarith
  have h0 := (grid_zero_mem_and_den (modulus M) (modulus_pos M)).1
  constructor
  · unfold originMean
    exact sum_nonneg (fun r _=>mul_nonneg (canonicalGridAtomProb_nonneg M hM0 r) (circleGap_bounds r).1)
  · unfold originMean
    rw [←Finset.sum_erase_add _ _ h0]
    have hz : circleGap 0=0 := by simp [circleGap]
    simp only [hz,mul_zero,add_zero]
    have hsum : (∑ r∈(rationalGrid (modulus M)).erase 0,canonicalGridAtomProb M r)=
        canonicalGridOtail M/canonicalGridMtotal M := by
      unfold canonicalGridAtomProb finiteGridAtomProbability
      rw [←Finset.sum_div]
      rfl
    calc
      _≤∑ r∈(rationalGrid (modulus M)).erase 0,canonicalGridAtomProb M r*(1/2) := by
        apply sum_le_sum
        intro r _
        exact mul_le_mul_of_nonneg_left (circleGap_bounds r).2 (canonicalGridAtomProb_nonneg M hM0 r)
      _=canonicalGridOtail M/(2*canonicalGridMtotal M) := by rw [←Finset.sum_mul,hsum]; ring
      _≤Ebar := by
        unfold Ebar
        apply (div_le_iff₀ (by positivity : 0<2*canonicalGridMtotal M)).2
        have hO := canonicalGridOtail_bounds M
        have hOb : 0≤Obar := hO.1.trans hO.2
        nlinarith [mul_le_mul_of_nonneg_right hM.le hOb]

#print axioms gridDenom_sum_filter_canonical
#print axioms canonicalGridBtotal_bounds
#print axioms canonicalGridTtail_bounds
#print axioms canonicalGridOtail_bounds
#print axioms canonicalGridMtotal_eventual_bounds
#print axioms canonicalGrid_originMean_bounds
end SineResonance
