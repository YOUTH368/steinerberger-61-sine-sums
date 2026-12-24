/- SPDX-License-Identifier: MIT -/
import QuarticCanonicalAtomBridge
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic

/-- Full actual n-scaled raw quartic max-BL norm approximated uniformly
by its canonical finite-mode prefix norm. -/
theorem actualOriginalQuartic_BL_cutoff (M n : ℕ) (hn : 2≤n) :
    |originalQuarticScaledBL n-
      finiteQuarticRawMaxBL (sharpPositivePrefix M) sharpFourierWeight (2*Nat.factorial M) n|≤
        quarticMajorantTail quarticActualMajorant M := by
  apply originalQuarticScaledBL_cutoff_of_test_bound n hn (sharpPositivePrefix M)
    sharpFourierWeight (2*Nat.factorial M) (quarticMajorantTail quarticActualMajorant M)
  intro ψ hψ hp hb hl
  have hc : Continuous ψ := by
    have hLip : LipschitzWith 1 ψ := LipschitzWith.of_dist_le_mul fun x y=>by
      simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hl x y
    exact hLip.continuous
  rw [originalQuarticScaledTest_eq_actualScaledDiff,
    canonicalQuarticRawDiscrepancy_eq_prefixScaledDiff n M ψ hc hp hb hl]
  exact actualQuartic_full_scaled_cutoff n M hn ψ hc hp hb hl

/-- Quantitative actual oscillation: one fixed positive integer progression
modulus gives an eventual positive separation between n-scaled BL values at
residues 0 and Q−1, with a positive gap depending only on original modes
1 and 2. This conclusion concerns the full original infinite series. -/
theorem actualOriginalQuartic_raw_maxBL_fixed_progression_gap :
    0 < δ₄ sharpFourierWeight ∧
      ∃ Q : ℕ, 0 < Q ∧ ∀ᶠ k in atTop,
        δ₄ sharpFourierWeight/2 ≤
          ((Q*k:ℕ):ℝ)*powerMeasureBLNorm
            (actualFinitePowerMeasure (Q*k) 4) (actualAtomPowerMeasure 4) 2 -
          ((Q*k+(Q-1):ℕ):ℝ)*powerMeasureBLNorm
            (actualFinitePowerMeasure (Q*k+(Q-1)) 4) (actualAtomPowerMeasure 4) 2 := by
  let S := sharpPositivePrefix
  let b := sharpFourierWeight
  let Q (M : ℕ) := 2*Nat.factorial M
  let F := originalQuarticScaledBL
  let G (M n : ℕ) := finiteQuarticRawMaxBL (S M) b (Q M) n
  let I (M : ℕ) := ∑ r∈rationalGrid (Q M),gridFirstMoment (S M) b (Q M) 4 r
  let c (M : ℕ) := LPOptimal false (rationalGrid (Q M)) (gridMassCorrection (S M) b (Q M) 0 4) (I M)
  let d (M : ℕ) := LPOptimal false (rationalGrid (Q M)) (gridMassCorrection (S M) b (Q M) (Q M-1) 4) (I M)
  have hδ : 0<δ₄ b := δ₄_pos b (positive_sharpFourierWeight 1) (positive_sharpFourierWeight 2)
  have hQ (M : ℕ) : 0<Q M := by unfold Q; positivity
  have hS (M m : ℕ) (hm : m∈S M) : 0 < m := (sharpPositivePrefix_mem M m).1 hm |>.1
  have hdiv (M m : ℕ) (hm : m∈S M) : m∣Q M := by
    obtain ⟨hm0,hmM⟩ := (sharpPositivePrefix_mem M m).1 hm
    exact (Nat.dvd_factorial hm0 hmM).trans (Nat.dvd_mul_left _ _)
  have hcut : ∀ᶠ M in atTop,∀ᶠ n in atTop,
      |F n-G M n|≤quarticMajorantTail quarticActualMajorant M := by
    apply Eventually.of_forall
    intro M
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    exact actualOriginalQuartic_BL_cutoff M n hn
  have hc : ∀ᶠ M in atTop,Tendsto (fun k=>G M (Q M*k)) atTop (𝓝 (c M)) := by
    apply Eventually.of_forall
    intro M
    simpa only [G,c,I,add_zero] using actual_finite_quartic_maxBL_progression_limit
      (S M) b (Q M) 0 (hQ M) (hS M) (hdiv M)
  have hd : ∀ᶠ M in atTop,Tendsto (fun k=>G M (Q M*k+(Q M-1))) atTop (𝓝 (d M)) :=
    Eventually.of_forall fun M=>actual_finite_quartic_maxBL_progression_limit
      (S M) b (Q M) (Q M-1) (hQ M) (hS M) (hdiv M)
  have hgap : ∀ᶠ M in atTop,δ₄ b≤c M-d M := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with M hM
    exact actual_quartic_grid_max_LP_gap_quantitative (S M) b (Nat.factorial M)
      (Nat.factorial_pos M) (hS M) (fun m _=>(positive_sharpFourierWeight m).le)
      ((sharpPositivePrefix_mem M 1).2 ⟨by norm_num,by omega⟩)
      ((sharpPositivePrefix_mem M 2).2 ⟨by norm_num,hM⟩)
      (positive_sharpFourierWeight 1) (positive_sharpFourierWeight 2)
  obtain ⟨M,hMQ,hSep⟩ := QuarticProfiniteTransfer.fixed_progression_gap_of_cutoff
    F G (quarticMajorantTail quarticActualMajorant) c d Q (δ₄ b) hδ
    actualQuartic_full_scaled_cutoff_tail_tendsto hcut (Eventually.of_forall hQ) hc hd hgap
  refine ⟨hδ,Q M,hMQ,?_⟩
  have hp : Tendsto (fun k : ℕ=>Q M*k) atTop atTop := by
    simpa only [add_zero] using QuarticProfiniteTransfer.progression_tendsto (Q M) 0 hMQ
  have hq := QuarticProfiniteTransfer.progression_tendsto (Q M) (Q M-1) hMQ
  filter_upwards [hSep,hp.eventually (eventually_ge_atTop (2:ℕ)),hq.eventually (eventually_ge_atTop (2:ℕ))]
    with k hK h₁ h₂
  unfold F at hK
  rw [originalQuarticScaledBL_eq_measure _ h₁,originalQuarticScaledBL_eq_measure _ h₂] at hK
  exact hK

#print axioms actualOriginalQuartic_BL_cutoff
#print axioms actualOriginalQuartic_raw_maxBL_fixed_progression_gap
end SineResonance
