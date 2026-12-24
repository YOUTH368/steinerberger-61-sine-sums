/- SPDX-License-Identifier: MIT -/
import QuarticCanonicalPrefixTransfer
import ActualQuarticUnconditionalCutoff
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set Finset
open scoped Topology Interval BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing Stein61 Stein61Rate Stein61Fourier SingleModeSuperquadratic

/-- Finite actual scaled grid BL test values are bounded at each valid n.
This uses only finite p-mass integrability and finitely many atom masses. -/
theorem quarticRawFiniteBLValues_bdd (S : Finset ℕ) (b : ℕ→ℝ) (Q n : ℕ)
    (hn : 2≤n) (hS : ∀ m ∈ S, 0 < m) :
    BddAbove (BLSequenceValues false (finiteQuarticRawDiscrepancy S b Q) n) := by
  let f (x : ℝ) := |finiteModeTail S b n x|^(4:ℝ)
  let A := (n:ℝ)*(∫ x in (0:ℝ)..1,f x)
  let C := ∑ r∈rationalGrid Q,|gridAtomMass S b Q 4 r|
  have hi : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
      (finiteModeTail_power_integrableOn S b n hn hS 4 0 1 (by norm_num) zero_le_one)
  refine ⟨(n:ℝ)*(A+C),?_⟩
  rintro z ⟨G,L,ψ,⟨⟨hG,hL,hG1,hL1,_⟩,hc,hper,hb,hLip⟩,rfl⟩
  have hψI := hi.continuousOn_mul hc.continuousOn
  have hInt : |∫ x in (0:ℝ)..1,ψ x*f x|≤∫ x in (0:ℝ)..1,f x := by
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    apply intervalIntegral.integral_mono_on zero_le_one hψI.abs hi
    intro x _
    rw [abs_mul,abs_of_nonneg (show 0≤f x by unfold f; positivity)]
    exact mul_le_of_le_one_left (by unfold f; positivity) ((hb x).trans hG1)
  have hAtom : |∑ r∈rationalGrid Q,gridAtomMass S b Q 4 r*ψ r|≤C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold C
    apply sum_le_sum
    intro r _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((hb r).trans hG1)
  unfold finiteQuarticRawDiscrepancy
  change |(n:ℝ)*((n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*f x)-
      ∑ r∈rationalGrid Q,gridAtomMass S b Q 4 r*ψ r)|≤_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
  exact add_le_add (mul_le_mul_of_nonneg_left hInt (Nat.cast_nonneg n)) hAtom

/-- The known exact finite sharp-rate grid BL theorem implies leading weak
convergence on residue-zero progression for any single admissible test. -/
theorem finiteQuarticGrid_weak_limit (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ)
    (hQ : 0<Q) (hS : ∀ m ∈ S, 0 < m) (hdiv : ∀m∈S,m∣Q)
    (ψ : ℝ→ℝ) (hc : Continuous ψ) (hper : Function.Periodic ψ 1)
    (hb : ∀ x,|ψ x|≤1) (hl : ∀ x y,|ψ x-ψ y|≤|x-y|) :
    Tendsto (fun k : ℕ=>((Q*k:ℕ):ℝ)*(∫ x in (0:ℝ)..1,
      ψ x*|finiteModeTail S b (Q*k) x|^(4:ℝ))) atTop
      (𝓝 (∑ r∈rationalGrid Q,gridAtomMass S b Q 4 r*ψ r)) := by
  let C := LPOptimal false (rationalGrid Q) (gridMassCorrection S b Q 0 4)
    (∑ r∈rationalGrid Q,gridFirstMoment S b Q 4 r)
  let F (k : ℕ) := ((Q*k:ℕ):ℝ)*(∫ x in (0:ℝ)..1,
      ψ x*|finiteModeTail S b (Q*k) x|^(4:ℝ))
  let A := ∑ r∈rationalGrid Q,gridAtomMass S b Q 4 r*ψ r
  have hNorm := actual_finite_quartic_maxBL_progression_limit S b Q 0 hQ hS hdiv
  have hNorm' : Tendsto (fun k=>finiteQuarticRawMaxBL S b Q (Q*k)) atTop (𝓝 C) := by
    simpa only [add_zero,C] using hNorm
  have hK : ∀ᶠ k : ℕ in atTop,2≤Q*k :=
    (QuarticProfiniteTransfer.progression_tendsto Q 0 hQ).eventually
      (eventually_ge_atTop 2) |>.mono (fun k hk=>by simpa using hk)
  have hBound : ∀ᶠ k : ℕ in atTop,|F k-A|≤(|C|+1)/((Q*k:ℕ):ℝ) := by
    filter_upwards [hK,hNorm'.eventually_lt_const (show C < |C| + 1 by linarith [le_abs_self C])] with k hk hN
    have hA : BLAdmissible false 1 1 ψ :=
      ⟨⟨by norm_num,by norm_num,le_rfl,le_rfl,by norm_num⟩,hc,hper,hb,
        fun x y=>by simpa only [one_mul] using hl x y⟩
    have hz : |finiteQuarticRawDiscrepancy S b Q (Q*k) ψ|≤finiteQuarticRawMaxBL S b Q (Q*k) :=
      le_csSup (quarticRawFiniteBLValues_bdd S b Q (Q*k) hk hS) ⟨1,1,ψ,hA,rfl⟩
    have hkR : (0:ℝ)<((Q*k:ℕ):ℝ) := by exact_mod_cast (show 0<Q*k by omega)
    apply (le_div_iff₀ hkR).2
    have he : ((Q*k:ℕ):ℝ)*|F k-A|=|finiteQuarticRawDiscrepancy S b Q (Q*k) ψ| := by
      unfold F A finiteQuarticRawDiscrepancy
      rw [abs_mul,abs_of_pos hkR]
    rw [mul_comm,he]
    exact hz.trans hN.le
  have hAt : Tendsto (fun k : ℕ=>((Q*k:ℕ):ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    simpa only [add_zero] using QuarticProfiniteTransfer.progression_tendsto Q 0 hQ
  have h0 : Tendsto (fun k : ℕ=>(|C|+1)/((Q*k:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hAt
  have hD : Tendsto (fun k=>F k-A) atTop (𝓝 0) :=
    squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hBound) h0
  have h := hD.add_const A
  simpa only [sub_add_cancel,zero_add,F,A] using h

/-- Canonical finite rational atom identity by uniqueness of the actual
leading weak limit along the same honest integer progression. No comparison
of different rational-grid labels is necessary. -/
theorem canonicalQuarticPrefix_atom_eq (M : ℕ) (ψ : ℝ→ℝ)
    (hc : Continuous ψ) (hper : Function.Periodic ψ 1)
    (hb : ∀ x,|ψ x|≤1) (hl : ∀ x y,|ψ x-ψ y|≤|x-y|) :
    actualQuarticPrefixAtomTest M ψ=
      ∑ r∈rationalGrid (2*Nat.factorial M),
        gridAtomMass (sharpPositivePrefix M) sharpFourierWeight (2*Nat.factorial M) 4 r*ψ r := by
  let Q := 2*Nat.factorial M
  let S := sharpPositivePrefix M
  let b := sharpFourierWeight
  have hQ : 0<Q := by unfold Q; positivity
  have hS (m : ℕ) (hm : m∈S) : 0 < m := (sharpPositivePrefix_mem M m).1 hm |>.1
  have hdiv (m : ℕ) (hm : m∈S) : m∣Q := by
    obtain ⟨hm0,hmM⟩ := (sharpPositivePrefix_mem M m).1 hm
    exact (Nat.dvd_factorial hm0 hmM).trans (Nat.dvd_mul_left _ _)
  have hGrid := finiteQuarticGrid_weak_limit S b Q hQ hS hdiv ψ hc hper hb hl
  have hActual := centeredErrorPrefix_cycle_tendsto M 4 (by norm_num) ψ hc hper 1 (by norm_num) hb
  have hActual' : Tendsto (fun n=>actualQuarticPrefixDensityTest n M ψ) atTop
      (𝓝 (actualQuarticPrefixAtomTest M ψ)) := by
    simpa only [actualQuarticPrefixDensityTest,actualQuarticPrefixAtomTest,Real.rpow_ofNat] using hActual
  have hprog : Tendsto (fun k : ℕ=>Q*k) atTop atTop := by
    simpa only [add_zero] using QuarticProfiniteTransfer.progression_tendsto Q 0 hQ
  have hA := hActual'.comp hprog
  have hA' : Tendsto (fun k : ℕ=>((Q*k:ℕ):ℝ)*(∫ x in (0:ℝ)..1,
      ψ x*|finiteModeTail S b (Q*k) x|^(4:ℝ))) atTop
      (𝓝 (actualQuarticPrefixAtomTest M ψ)) := by
    apply hA.congr
    intro k
    unfold actualQuarticPrefixDensityTest
    simp only [Function.comp_apply]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    unfold S b
    change ψ x*|centeredErrorPrefix (Q*k) M x|^4 =
      ψ x*|finiteModeTail (sharpPositivePrefix M) sharpFourierWeight (Q*k) x|^(4:ℝ)
    rw [canonicalQuarticPrefix_power,Real.rpow_ofNat]
  exact tendsto_nhds_unique hA' hGrid

/-- Full tested discrepancy is the exact existing actual quartic cutoff
object. -/
theorem originalQuarticScaledTest_eq_actualScaledDiff (n : ℕ) (ψ : ℝ→ℝ) :
    originalQuarticScaledTest n ψ=quarticActualScaledDiff n ψ := by
  unfold originalQuarticScaledTest quarticActualScaledDiff actualQuarticAtomTest actualAtomTest actualQuarticDensityTest
  rw [actualFiniteTest_interval]
  simp only [Real.rpow_ofNat]

theorem canonicalQuarticRawDiscrepancy_eq_prefixScaledDiff (n M : ℕ) (ψ : ℝ→ℝ)
    (hc : Continuous ψ) (hper : Function.Periodic ψ 1)
    (hb : ∀ x,|ψ x|≤1) (hl : ∀ x y,|ψ x-ψ y|≤|x-y|) :
    finiteQuarticRawDiscrepancy (sharpPositivePrefix M) sharpFourierWeight
        (2*Nat.factorial M) n ψ=quarticPrefixScaledDiff n M ψ := by
  unfold finiteQuarticRawDiscrepancy quarticPrefixScaledDiff
  rw [canonicalQuarticPrefix_atom_eq M ψ hc hper hb hl]
  unfold actualQuarticPrefixDensityTest
  simp_rw [canonicalQuarticPrefix_power,Real.rpow_ofNat]

/-- Unconditional original full infinite p=4 raw maximum-budget BL scaled
coefficient has no finite real limit. Exact actual centered sine measures,
not just finite prefix or an abstract model. -/
theorem actualOriginalQuartic_raw_maxBL_no_limit :
    ¬∃ L : ℝ,Tendsto (fun n : ℕ=>(n:ℝ)*
      powerMeasureBLNorm (actualFinitePowerMeasure n 4) (actualAtomPowerMeasure 4) 2)
      atTop (𝓝 L) := by
  apply originalQuarticRawMaxMeasure_no_limit_of_canonical_cutoff
    (quarticMajorantTail quarticActualMajorant) actualQuartic_full_scaled_cutoff_tail_tendsto
  apply Eventually.of_forall
  intro M
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  intro ψ hψ hp hb hl
  have hc : Continuous ψ := by
    have hLip : LipschitzWith 1 ψ := LipschitzWith.of_dist_le_mul fun x y=>by
      simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hl x y
    exact hLip.continuous
  rw [originalQuarticScaledTest_eq_actualScaledDiff,
    canonicalQuarticRawDiscrepancy_eq_prefixScaledDiff n M ψ hc hp hb hl]
  exact actualQuartic_full_scaled_cutoff n M hn ψ hc hp hb hl

#print axioms finiteQuarticGrid_weak_limit
#print axioms canonicalQuarticPrefix_atom_eq
#print axioms actualOriginalQuartic_raw_maxBL_no_limit
end SineResonance
