/- SPDX-License-Identifier: MIT -/
import QuarticGenericExtremaLimit
import QuarticSumProfiniteExtrema
set_option warningAsError true
noncomputable section
open Filter Set Finset
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer

/-- The genuine actual raw scaled measure BL norm, sum=true means B=1,
sum=false means B=2 (maximum budget). -/
def actualQuarticRawScaledMeasure (sum : Bool) (n : ℕ) : ℝ :=
  (n:ℝ)*powerMeasureBLNorm (actualFinitePowerMeasure n 4) (actualAtomPowerMeasure 4)
    (if sum then 1 else 2)

def quarticRawFiniteMin (sum : Bool) (M : ℕ) : ℝ :=
  if sum then quarticSumFiniteMin M else quarticFiniteMin M

def quarticRawFiniteMax (sum : Bool) (M : ℕ) : ℝ :=
  if sum then quarticSumFiniteMax M else quarticFiniteMax M

/-- With either BL norm convention, every sufficiently large n is bracketed
by one finite LP residue grid's extrema, plus explicit uniform cutoff tail
and arbitrary positive progression-convergence slack η. -/
theorem actualQuartic_raw_eventual_finite_bounds (sum : Bool) (M : ℕ) (η : ℝ) (hη : 0<η) :
    ∀ᶠ n in atTop,
      quarticRawFiniteMin sum M-quarticMajorantTail quarticActualMajorant M-η≤
        actualQuarticRawScaledMeasure sum n ∧
      actualQuarticRawScaledMeasure sum n≤
        quarticRawFiniteMax sum M+quarticMajorantTail quarticActualMajorant M+η := by
  cases sum
  · change ∀ᶠ n in atTop, quarticFiniteMin M-quarticMajorantTail quarticActualMajorant M-η≤
        actualQuarticRawScaledMeasure false n ∧ actualQuarticRawScaledMeasure false n≤
        quarticFiniteMax M+quarticMajorantTail quarticActualMajorant M+η
    apply eventually_between_residue_bounds (actualQuarticRawScaledMeasure false)
      (finiteQuarticRawMaxBL (sharpPositivePrefix M) sharpFourierWeight (modulus M))
      (modulus M) (quarticResidueValue M) _ _ _ η (modulus_pos M) hη
    · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
      have h := actualOriginalQuartic_BL_cutoff M n hn
      rw [originalQuarticScaledBL_eq_measure n hn] at h
      exact h
    · intro j hj
      have hS (m:ℕ) (hm : m∈sharpPositivePrefix M) : 0 < m := (sharpPositivePrefix_mem M m).1 hm |>.1
      have hdiv (m:ℕ) (hm : m∈sharpPositivePrefix M) : m∣modulus M := by
        obtain ⟨hm0,hmM⟩ := (sharpPositivePrefix_mem M m).1 hm
        exact (Nat.dvd_factorial hm0 hmM).trans (Nat.dvd_mul_left _ _)
      exact actual_finite_quartic_maxBL_progression_limit (sharpPositivePrefix M) sharpFourierWeight
        (modulus M) j (modulus_pos M) hS hdiv
    · intro j hj
      have hj' : quarticResidueValue M j ∈ quarticFiniteResidueValues M := mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩
      exact ⟨Finset.min'_le _ _ hj',Finset.le_max' _ _ hj'⟩
  · change ∀ᶠ n in atTop, quarticSumFiniteMin M-quarticMajorantTail quarticActualMajorant M-η≤
        actualQuarticRawScaledMeasure true n ∧ actualQuarticRawScaledMeasure true n≤
        quarticSumFiniteMax M+quarticMajorantTail quarticActualMajorant M+η
    apply eventually_between_residue_bounds (actualQuarticRawScaledMeasure true)
      (finiteQuarticRawSumBL (sharpPositivePrefix M) sharpFourierWeight (modulus M))
      (modulus M) (quarticSumResidueValue M) _ _ _ η (modulus_pos M) hη
    · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
      have h := actualOriginalQuartic_sumBL_cutoff M n hn
      rw [originalQuarticScaledSumBL_eq_measure n hn] at h
      exact h
    · intro j hj
      have hS (m:ℕ) (hm : m∈sharpPositivePrefix M) : 0 < m := (sharpPositivePrefix_mem M m).1 hm |>.1
      have hdiv (m:ℕ) (hm : m∈sharpPositivePrefix M) : m∣modulus M := by
        obtain ⟨hm0,hmM⟩ := (sharpPositivePrefix_mem M m).1 hm
        exact (Nat.dvd_factorial hm0 hmM).trans (Nat.dvd_mul_left _ _)
      exact actual_finite_quartic_sumBL_progression_limit (sharpPositivePrefix M) sharpFourierWeight
        (modulus M) j (modulus_pos M) hS hdiv
    · intro j hj
      have hj' : quarticSumResidueValue M j ∈ quarticSumFiniteResidueValues M := mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩
      exact ⟨Finset.min'_le _ _ hj',Finset.le_max' _ _ hj'⟩

/-- Exact liminf and limsup of the genuine full raw quartic measure scaled
BL distance are attained by divergent subsequences. The finite LP grid
extrema approximate them with the same explicit vanishing tail, for either
norm convention. -/
theorem actualQuartic_raw_exact_liminf_limsup (sum : Bool) :
    (∀ M, |quarticRawFiniteMin sum M-liminf (actualQuarticRawScaledMeasure sum) atTop|≤
       quarticMajorantTail quarticActualMajorant M ∧
       |quarticRawFiniteMax sum M-limsup (actualQuarticRawScaledMeasure sum) atTop|≤
       quarticMajorantTail quarticActualMajorant M) ∧
    (∃ p : ℕ→ℕ, Tendsto p atTop atTop ∧
      Tendsto (fun k=>actualQuarticRawScaledMeasure sum (p k)) atTop
        (𝓝 (liminf (actualQuarticRawScaledMeasure sum) atTop))) ∧
    (∃ p : ℕ→ℕ, Tendsto p atTop atTop ∧
      Tendsto (fun k=>actualQuarticRawScaledMeasure sum (p k)) atTop
        (𝓝 (limsup (actualQuarticRawScaledMeasure sum) atTop))) := by
  cases sum
  · obtain ⟨A,B,⟨a,ha⟩,⟨b,hb⟩,_,happrox⟩ := actualOriginalQuartic_profinite_extrema
    have hA := (quarticProfiniteLimit_spec a).1
    have hB := (quarticProfiniteLimit_spec b).1
    rw [ha] at hA
    rw [hb] at hB
    have ha' : ∃ p : ℕ→ℕ, Tendsto p atTop atTop ∧
        Tendsto (fun k=>actualQuarticRawScaledMeasure false (p k)) atTop (𝓝 A) :=
      ⟨representative a.residues,representative_tendsto _,hA⟩
    have hb' : ∃ p : ℕ→ℕ, Tendsto p atTop atTop ∧
        Tendsto (fun k=>actualQuarticRawScaledMeasure false (p k)) atTop (𝓝 B) :=
      ⟨representative b.residues,representative_tendsto _,hB⟩
    have h := liminf_limsup_of_grid_approx (actualQuarticRawScaledMeasure false)
      (quarticRawFiniteMin false) (quarticRawFiniteMax false)
      (quarticMajorantTail quarticActualMajorant) A B actualQuartic_full_scaled_cutoff_tail_tendsto
      happrox (actualQuartic_raw_eventual_finite_bounds false) ha' hb'
    rw [h.1,h.2]
    exact ⟨happrox,ha',hb'⟩
  · obtain ⟨A,B,⟨a,ha⟩,⟨b,hb⟩,_,happrox⟩ := actualOriginalQuartic_sum_profinite_extrema
    have hA := (quarticSumProfiniteLimit_spec a).1
    have hB := (quarticSumProfiniteLimit_spec b).1
    rw [ha] at hA
    rw [hb] at hB
    have ha' : ∃ p : ℕ→ℕ, Tendsto p atTop atTop ∧
        Tendsto (fun k=>actualQuarticRawScaledMeasure true (p k)) atTop (𝓝 A) :=
      ⟨representative a.residues,representative_tendsto _,hA⟩
    have hb' : ∃ p : ℕ→ℕ, Tendsto p atTop atTop ∧
        Tendsto (fun k=>actualQuarticRawScaledMeasure true (p k)) atTop (𝓝 B) :=
      ⟨representative b.residues,representative_tendsto _,hB⟩
    have h := liminf_limsup_of_grid_approx (actualQuarticRawScaledMeasure true)
      (quarticRawFiniteMin true) (quarticRawFiniteMax true)
      (quarticMajorantTail quarticActualMajorant) A B actualQuartic_full_scaled_cutoff_tail_tendsto
      happrox (actualQuartic_raw_eventual_finite_bounds true) ha' hb'
    rw [h.1,h.2]
    exact ⟨happrox,ha',hb'⟩

#print axioms actualQuartic_raw_eventual_finite_bounds
#print axioms actualQuartic_raw_exact_liminf_limsup
end SineResonance
