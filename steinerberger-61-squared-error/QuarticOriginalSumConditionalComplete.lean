/- SPDX-License-Identifier: MIT -/
import QuarticFactorialLimitTransfer
import ActualQuarticBLNormCutoff
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology Pointwise BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic

def originalQuarticScaledSumBL (n : ℕ) : ℝ :=
  BLSequenceNorm true originalQuarticScaledTest n

theorem originalQuarticScaledSumBL_eq_measure (n : ℕ) (hn : 2≤n) :
    originalQuarticScaledSumBL n =
      (n:ℝ)*powerMeasureBLNorm (actualFinitePowerMeasure n 4) (actualAtomPowerMeasure 4) 1 := by
  have hnR : 0≤(n:ℝ) := Nat.cast_nonneg n
  have he :
      BLSequenceValues true originalQuarticScaledTest n =
      (n:ℝ) • powerMeasureBLValues (actualFinitePowerMeasure n 4) (actualAtomPowerMeasure 4) 1 := by
    ext z
    constructor
    · rintro ⟨G,L,ψ,⟨⟨hG,hL,hG1,hL1,hSum⟩,hc,hper,hb,hLip⟩,rfl⟩
      rw [mem_smul_set]
      refine ⟨_,⟨ψ,G,L,hc.measurable,hper,hG,hL,hG1,hL1,hSum (by rfl),hb,hLip,rfl⟩,?_⟩
      rw [originalQuarticScaledTest_eq_measure n hn ψ,abs_mul,abs_of_nonneg hnR,smul_eq_mul]
    · rintro ⟨z,⟨ψ,G,L,hψ,hper,hG,hL,hG1,hL1,hSum,hb,hLip,rfl⟩,rfl⟩
      have hLip' : LipschitzWith ⟨L,hL⟩ ψ := by
        apply LipschitzWith.of_dist_le_mul
        intro x y
        rw [Real.dist_eq,Real.dist_eq]
        change |ψ x-ψ y|≤L*|x-y|
        exact hLip x y
      refine ⟨G,L,ψ,⟨⟨hG,hL,hG1,hL1,by intro _; exact hSum⟩,hLip'.continuous,hper,hb,hLip⟩,?_⟩
      rw [originalQuarticScaledTest_eq_measure n hn ψ,abs_mul,abs_of_nonneg hnR]
      rfl
  unfold originalQuarticScaledSumBL BLSequenceNorm powerMeasureBLNorm
  rw [he,Real.sSup_smul_of_nonneg hnR,smul_eq_mul]

def finiteQuarticRawSumBL (S : Finset ℕ) (b : ℕ→ℝ) (Q n : ℕ) : ℝ :=
    BLSequenceNorm true (finiteQuarticRawDiscrepancy S b Q) n

theorem finiteQuarticRawSumBL_progression_eq (S : Finset ℕ) (b : ℕ→ℝ) (Q j k : ℕ) :
    finiteQuarticRawSumBL S b Q (Q*k+j) =
      BLSequenceNorm true (gridActualDiscrepancy S b Q j 4) k := by
  rfl

/-- Actual subsequential raw sum-budget nD limit formula at every residue,
with a common denominator grid. -/
theorem actual_finite_quartic_sumBL_progression_limit (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ)
    (hQ : 0<Q) (hS : ∀ freq ∈ S, 0 < freq) (hdiv : ∀ freq ∈ S, freq ∣ Q) :
    Tendsto (fun k=>finiteQuarticRawSumBL S b Q (Q*k+j)) atTop
      (𝓝 (LPOptimal true (rationalGrid Q) (gridMassCorrection S b Q j 4)
        (∑ r∈rationalGrid Q,gridFirstMoment S b Q 4 r))) := by
  simp_rw [finiteQuarticRawSumBL_progression_eq]
  exact actual_finite_grid_BL_limit true S b Q j hQ hS hdiv 4 (by norm_num)




theorem actualOriginalQuartic_sumBL_cutoff (M n : ℕ) (hn : 2≤n) :
    |originalQuarticScaledSumBL n-
      finiteQuarticRawSumBL (sharpPositivePrefix M) sharpFourierWeight (2*Nat.factorial M) n|≤
        quarticMajorantTail quarticActualMajorant M := by
  have hF : originalQuarticScaledSumBL n = BLSequenceNorm true quarticActualScaledDiff n := by
    unfold originalQuarticScaledSumBL
    have h : originalQuarticScaledTest = quarticActualScaledDiff := funext fun k=>funext fun ψ=>originalQuarticScaledTest_eq_actualScaledDiff k ψ
    rw [h]
  have hG : finiteQuarticRawSumBL (sharpPositivePrefix M) sharpFourierWeight (2*Nat.factorial M) n =
      BLSequenceNorm true (fun k=>quarticPrefixScaledDiff k M) n := by
    unfold finiteQuarticRawSumBL BLSequenceNorm
    congr 1
    ext z
    constructor <;> rintro ⟨G,L,ψ,hA,rfl⟩
    · refine ⟨G,L,ψ,hA,?_⟩
      rw [canonicalQuarticRawDiscrepancy_eq_prefixScaledDiff n M ψ hA.2.1 hA.2.2.1
        (fun x=>(hA.2.2.2.1 x).trans hA.1.2.2.1)
        (fun x y=>(hA.2.2.2.2 x y).trans (mul_le_of_le_one_left (abs_nonneg _) hA.1.2.2.2.1))]
    · refine ⟨G,L,ψ,hA,?_⟩
      rw [canonicalQuarticRawDiscrepancy_eq_prefixScaledDiff n M ψ hA.2.1 hA.2.2.1
        (fun x=>(hA.2.2.2.1 x).trans hA.1.2.2.1)
        (fun x y=>(hA.2.2.2.2 x y).trans (mul_le_of_le_one_left (abs_nonneg _) hA.1.2.2.2.1))]
  rw [hF,hG]
  exact actualQuartic_BLNorm_cutoff true n M hn



/-- The full actual scaled quartic raw sum-BL norm has two distinct honest
finite subsequential limits along twice the factorial and one less than
twice the factorial. The limits inherit the supplied cutoff-independent lower bound. -/
theorem actualOriginalQuartic_sum_factorial_limits_of_gap
    (δ : ℝ) (hgap0 : ∀ᶠ M in atTop,
      δ≤LPOptimal true (rationalGrid (2*Nat.factorial M))
          (gridMassCorrection (sharpPositivePrefix M) sharpFourierWeight (2*Nat.factorial M) 0 4)
          (∑ r∈rationalGrid (2*Nat.factorial M),gridFirstMoment (sharpPositivePrefix M) sharpFourierWeight (2*Nat.factorial M) 4 r) -
        LPOptimal true (rationalGrid (2*Nat.factorial M))
          (gridMassCorrection (sharpPositivePrefix M) sharpFourierWeight (2*Nat.factorial M) (2*Nat.factorial M-1) 4)
          (∑ r∈rationalGrid (2*Nat.factorial M),gridFirstMoment (sharpPositivePrefix M) sharpFourierWeight (2*Nat.factorial M) 4 r)) :
    ∃ A B : ℝ, δ≤A-B ∧
      Tendsto (fun k:ℕ=>((2*Nat.factorial k:ℕ):ℝ)*powerMeasureBLNorm
        (actualFinitePowerMeasure (2*Nat.factorial k) 4) (actualAtomPowerMeasure 4) 1) atTop (𝓝 A) ∧
      Tendsto (fun k:ℕ=>((2*Nat.factorial k-1:ℕ):ℝ)*powerMeasureBLNorm
        (actualFinitePowerMeasure (2*Nat.factorial k-1) 4) (actualAtomPowerMeasure 4) 1) atTop (𝓝 B) := by
  let S := sharpPositivePrefix
  let b := sharpFourierWeight
  let Q (M : ℕ) := 2*Nat.factorial M
  let F := originalQuarticScaledSumBL
  let G (M n : ℕ) := finiteQuarticRawSumBL (S M) b (Q M) n
  let I (M : ℕ) := ∑ r∈rationalGrid (Q M),gridFirstMoment (S M) b (Q M) 4 r
  let c (M : ℕ) := LPOptimal true (rationalGrid (Q M)) (gridMassCorrection (S M) b (Q M) 0 4) (I M)
  let d (M : ℕ) := LPOptimal true (rationalGrid (Q M)) (gridMassCorrection (S M) b (Q M) (Q M-1) 4) (I M)
  let ε := quarticMajorantTail quarticActualMajorant
  let p (k:ℕ) := 2*Nat.factorial k
  let q (k:ℕ) := 2*Nat.factorial k-1
  have hp : Tendsto p atTop atTop := by
    apply tendsto_atTop_mono _ factorial_tendsto_atTop
    intro k
    unfold p
    omega
  have hq : Tendsto q atTop atTop := (tendsto_sub_atTop_nat 1).comp hp
  have hQ (M : ℕ) : 0<Q M := by unfold Q; positivity
  have hS (M m : ℕ) (hm : m∈S M) : 0 < m := (sharpPositivePrefix_mem M m).1 hm |>.1
  have hdiv (M m : ℕ) (hm : m∈S M) : m∣Q M := by
    obtain ⟨hm0,hmM⟩ := (sharpPositivePrefix_mem M m).1 hm
    exact (Nat.dvd_factorial hm0 hmM).trans (Nat.dvd_mul_left _ _)
  have hcut : ∀ᶠ M in atTop,∀ᶠ n in atTop, |F n-G M n|≤ε M := by
    apply Eventually.of_forall
    intro M
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    exact actualOriginalQuartic_sumBL_cutoff M n hn
  have hc : ∀ᶠ M in atTop,Tendsto (fun k=>G M (p k)) atTop (𝓝 (c M)) := by
    apply Eventually.of_forall
    intro M
    apply QuarticProfiniteTransfer.factorial_zero_residue_limit (G M) M
    simpa only [G,c,I,add_zero] using actual_finite_quartic_sumBL_progression_limit
      (S M) b (Q M) 0 (hQ M) (hS M) (hdiv M)
  have hd : ∀ᶠ M in atTop,Tendsto (fun k=>G M (q k)) atTop (𝓝 (d M)) := by
    apply Eventually.of_forall
    intro M
    apply QuarticProfiniteTransfer.factorial_last_residue_limit (G M) M
    exact actual_finite_quartic_sumBL_progression_limit (S M) b (Q M) (Q M-1) (hQ M) (hS M) (hdiv M)
  have hgap : ∀ᶠ M in atTop,δ≤c M-d M := hgap0
  have hε : Tendsto ε atTop (𝓝 0) := actualQuartic_full_scaled_cutoff_tail_tendsto
  obtain ⟨A,hA,hAcl⟩ := QuarticProfiniteTransfer.common_subsequence_limit_of_cutoffs F G ε c p hp hε hcut hc
  obtain ⟨B,hB,hBcl⟩ := QuarticProfiniteTransfer.common_subsequence_limit_of_cutoffs F G ε d q hq hε hcut hd
  have hgap' : ∀ᶠ M in atTop,δ≤A-B+2*ε M := by
    filter_upwards [hgap,hAcl,hBcl] with M hga ha hb
    obtain ⟨ha1,ha2⟩ := abs_le.mp ha
    obtain ⟨hb1,hb2⟩ := abs_le.mp hb
    linarith
  have hlim : Tendsto (fun M=>A-B+2*ε M) atTop (𝓝 (A-B)) := by
    simpa only [mul_zero,add_zero] using (hε.const_mul 2).const_add (A-B)
  refine ⟨A,B,ge_of_tendsto hlim hgap',?_,?_⟩
  · apply hA.congr'
    filter_upwards [hp.eventually (eventually_ge_atTop (2:ℕ))] with k hk
    exact originalQuarticScaledSumBL_eq_measure _ hk
  · apply hB.congr'
    filter_upwards [hq.eventually (eventually_ge_atTop (2:ℕ))] with k hk
    exact originalQuarticScaledSumBL_eq_measure _ hk


/-- Distinct actual factorial limits preclude any real limit of the
original sequence. This theorem is a pure consequence of eventual
subsequence convergence. -/
theorem actualQuartic_no_limit_of_distinct_factorials
    (δ A B : ℝ) (hδ : 0<δ) (hgap : δ≤A-B)
    (hA : Tendsto (fun k:ℕ=>((2*Nat.factorial k:ℕ):ℝ)*powerMeasureBLNorm
      (actualFinitePowerMeasure (2*Nat.factorial k) 4) (actualAtomPowerMeasure 4) 1) atTop (𝓝 A))
    (hB : Tendsto (fun k:ℕ=>((2*Nat.factorial k-1:ℕ):ℝ)*powerMeasureBLNorm
      (actualFinitePowerMeasure (2*Nat.factorial k-1) 4) (actualAtomPowerMeasure 4) 1) atTop (𝓝 B)) :
    ¬∃ L : ℝ, Tendsto (fun n:ℕ=>(n:ℝ)*powerMeasureBLNorm
      (actualFinitePowerMeasure n 4) (actualAtomPowerMeasure 4) 1) atTop (𝓝 L) := by
  have hp : Tendsto (fun k:ℕ=>2*Nat.factorial k) atTop atTop := by
    apply tendsto_atTop_mono _ factorial_tendsto_atTop
    intro k
    omega
  have hq : Tendsto (fun k:ℕ=>2*Nat.factorial k-1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp hp
  rintro ⟨L,hL⟩
  have hAL := tendsto_nhds_unique hA (hL.comp hp)
  have hBL := tendsto_nhds_unique hB (hL.comp hq)
  linarith




#print axioms originalQuarticScaledSumBL_eq_measure
#print axioms actual_finite_quartic_sumBL_progression_limit
#print axioms actualOriginalQuartic_sumBL_cutoff
#print axioms actualOriginalQuartic_sum_factorial_limits_of_gap
#print axioms actualQuartic_no_limit_of_distinct_factorials
end SineResonance
