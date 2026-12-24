/- SPDX-License-Identifier: MIT -/
import QuarticScaledMomentGap
import QuarticReducedDenom
import QuarticGridSumMomentTransfer
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
namespace SineResonance
open SineSquareTail Stein61 Stein61Rate Stein61Fourier SingleModeSuperquadratic

theorem prefix_resonant_image (M Q h : ℕ) (hQ : 0 < Q) :
    resonantModes (sharpPositivePrefix M) Q h =
      (sharpPositivePrefix (M/gridReducedDenom Q h)).image (fun k=>gridReducedDenom Q h*k) := by
  let q := gridReducedDenom Q h
  have hq : 0 < q := gridReducedDenom_pos Q h hQ
  ext m
  simp only [resonantModes,Finset.mem_filter,Finset.mem_image,sharpPositivePrefix_mem,
    grid_resonance_iff_dvd Q h m hQ]
  change (0 < m ∧ m ≤ M) ∧ q ∣ m ↔ ∃k,(0 < k ∧ k ≤ M/q) ∧ q*k=m
  constructor
  · rintro ⟨⟨hm,hM⟩,k,rfl⟩
    refine ⟨k,⟨?_,?_⟩,rfl⟩
    · exact Nat.pos_of_ne_zero (fun hz=>by simp [hz] at hm)
    · exact (Nat.le_div_iff_mul_le hq).2 (by simpa [mul_comm] using hM)
  · rintro ⟨k,⟨hk,hM⟩,rfl⟩
    exact ⟨⟨Nat.mul_pos hq hk,by simpa [mul_comm] using (Nat.le_div_iff_mul_le hq).1 hM⟩, Nat.dvd_mul_right q k⟩

theorem gridFirstMoment_quartic_eq (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ) (r : ℝ) :
    gridFirstMoment S b Q 4 r =
      ∫ y,|y| * finiteResProfile (resonantModes S Q (gridRootIndex Q r)) b y^4 := by
  unfold gridFirstMoment gridProfile finiteModeProfile
  apply integral_congr_ae
  filter_upwards with y
  rw [actual_microscopic_sum_eq,abs_neg,Real.rpow_ofNat]
  have h : |finiteResProfile (resonantModes S Q (gridRootIndex Q r)) b y|^4 =
      finiteResProfile (resonantModes S Q (gridRootIndex Q r)) b y^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]
  rw [h]

theorem gridMomentGap_nonneg (M Q : ℕ) (hQ : 0 < Q) (r : ℝ) :
    0 ≤ resonantMass (sharpPositivePrefix M) sharpFourierWeight Q (gridRootIndex Q r)/2 -
      gridFirstMoment (sharpPositivePrefix M) sharpFourierWeight Q 4 r := by
  rw [gridFirstMoment_quartic_eq]
  unfold resonantMass
  rw [prefix_resonant_image M Q _ hQ]
  let q := gridReducedDenom Q (gridRootIndex Q r)
  let K := sharpPositivePrefix (M/q)
  change 0 ≤ (∫ y,finiteResProfile (K.image (fun k=>q*k)) sharpFourierWeight y^4)/2 -
      ∫ y,|y| * finiteResProfile (K.image (fun k=>q*k)) sharpFourierWeight y^4
  by_cases hK : 1∈K
  · have h := quartic_scaled_moment_gap q K (gridReducedDenom_pos _ _ hQ)
      (fun k hk=>(sharpPositivePrefix_mem _ _).1 hk |>.1) hK
    have hq : 0<(q:ℝ) := by exact_mod_cast gridReducedDenom_pos Q (gridRootIndex Q r) hQ
    exact (show 0 ≤ (resonantWeightSum q K)^4/(q:ℝ)/1000 by positivity).trans h
  · have he : K=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro k hk
      have ⟨hk0,hkM⟩ := (sharpPositivePrefix_mem _ _).1 hk
      apply hK
      exact (sharpPositivePrefix_mem _ _).2 ⟨by decide,by omega⟩
    simp [he,finiteResProfile]

theorem gridMomentGap_zero (M Q : ℕ) (hM : 1 ≤ M) (hQ : 0 < Q) :
    (sharpFourierWeight 1)^4/1000 ≤ 
      resonantMass (sharpPositivePrefix M) sharpFourierWeight Q (gridRootIndex Q 0)/2 -
      gridFirstMoment (sharpPositivePrefix M) sharpFourierWeight Q 4 0 := by
  rw [gridFirstMoment_quartic_eq]
  unfold resonantMass
  rw [prefix_resonant_image M Q _ hQ]
  have hi : gridRootIndex Q 0=0 := by simp [gridRootIndex]
  have hq : gridReducedDenom Q (gridRootIndex Q 0)=1 := by
    rw [hi]
    simp [gridReducedDenom,Nat.div_self hQ]
  rw [hq]
  simp only [Nat.div_one,one_mul]
  have h1 : 1∈sharpPositivePrefix M := (sharpPositivePrefix_mem _ _).2 ⟨by decide,hM⟩
  have h := quartic_scaled_moment_gap 1 (sharpPositivePrefix M) (by decide)
    (fun k hk=>(sharpPositivePrefix_mem _ _).1 hk |>.1) h1
  simp only [one_mul,Nat.cast_one,div_one] at h
  apply le_trans _ h
  have hw : sharpFourierWeight 1≤resonantWeightSum 1 (sharpPositivePrefix M) := by
    unfold resonantWeightSum
    simp only [one_mul]
    exact single_le_sum (fun m _=>sharpPrefix_weight_nonneg m) h1
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sharpPrefix_weight_nonneg _) hw _) (by norm_num)

theorem gridMomentGap_aggregate (M Q : ℕ) (hM : 1 ≤ M) (hQ : 0 < Q) :
    (sharpFourierWeight 1)^4/1000 ≤ 
      (∑ r∈rationalGrid Q,resonantMass (sharpPositivePrefix M) sharpFourierWeight Q (gridRootIndex Q r)/2) -
      ∑ r∈rationalGrid Q,gridFirstMoment (sharpPositivePrefix M) sharpFourierWeight Q 4 r := by
  rw [←Finset.sum_sub_distrib]
  have hz : (0:ℝ)∈rationalGrid Q := by
    apply (rationalGrid_mem Q 0).2
    exact ⟨0,hQ,by simp [rationalCenter]⟩
  exact (gridMomentGap_zero M Q hM hQ).trans
    (single_le_sum (fun r _=>gridMomentGap_nonneg M Q hQ r) hz)

def canonicalQuarticSumGap : ℝ := min ((sharpFourierWeight 1)^4/1000) (δ₄ sharpFourierWeight)

theorem canonicalQuarticSumGap_pos : 0<canonicalQuarticSumGap := by
  unfold canonicalQuarticSumGap
  exact lt_min (by have h:=positive_sharpFourierWeight 1; positivity)
    (δ₄_pos _ (positive_sharpFourierWeight 1) (positive_sharpFourierWeight 2))

theorem actual_canonical_quartic_grid_sum_gap (M d : ℕ) (hM : 2 ≤ M) (hd : 0 < d) :
    canonicalQuarticSumGap ≤
      LPOptimal true (rationalGrid (2*d)) (gridMassCorrection (sharpPositivePrefix M) sharpFourierWeight (2*d) 0 4)
        (∑ r∈rationalGrid (2*d),gridFirstMoment (sharpPositivePrefix M) sharpFourierWeight (2*d) 4 r) -
      LPOptimal true (rationalGrid (2*d)) (gridMassCorrection (sharpPositivePrefix M) sharpFourierWeight (2*d) (2*d-1) 4)
        (∑ r∈rationalGrid (2*d),gridFirstMoment (sharpPositivePrefix M) sharpFourierWeight (2*d) 4 r) := by
  unfold canonicalQuarticSumGap δ₄
  exact actual_quartic_grid_sum_LP_gap_of_moment (sharpPositivePrefix M) sharpFourierWeight d hd
    (fun m hm=>(sharpPositivePrefix_mem _ _).1 hm |>.1)
    (fun m _=>sharpPrefix_weight_nonneg m)
    ((sharpPositivePrefix_mem _ _).2 ⟨by decide,by omega⟩)
    ((sharpPositivePrefix_mem _ _).2 ⟨by decide,hM⟩)
    (positive_sharpFourierWeight 1) (positive_sharpFourierWeight 2)
    _ (by have h:=positive_sharpFourierWeight 1; positivity)
    (gridMomentGap_aggregate M (2*d) (by omega) (by omega))

#print axioms gridMomentGap_nonneg
#print axioms gridMomentGap_zero
#print axioms gridMomentGap_aggregate
#print axioms actual_canonical_quartic_grid_sum_gap
end SineResonance
