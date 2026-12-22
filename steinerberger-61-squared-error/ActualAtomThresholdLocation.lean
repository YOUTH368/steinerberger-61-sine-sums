/- SPDX-License-Identifier: MIT -/
import AtomThresholdLocation
import ActualPAtomDistributionFinal
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Topology
namespace SineGeneralP
open SineSquareTail

theorem actualAtomThreshold_cutoff_bounded_distance {p : ℝ} (hp : 1<p) :
    ∀ᶠ X : ℝ in atTop, ∃ K : ℕ, 0<K ∧ |(K:ℝ)-X|≤2 ∧
      ∀ q : ℕ,0<q → (atomThreshold p X<actualDenominatorMass p (q:ℝ) ↔ q≤K) := by
  let κ := actualLimitingMass p
  let M := actualDenominatorErrorConst p hp
  let a := 2*p+1
  let C := 1+max 1 (2*M/κ)
  have ha : 1≤a := by dsimp [a]; linarith
  have hκ : 0<κ := actual_limiting_mass_pos hp
  have hC : 1≤C := by dsimp [C]; linarith [le_max_left (1:ℝ) (2*M/κ)]
  have hCbig : 2*M<κ*C := by
    have h := (div_le_iff₀ hκ).mp (show 2*M/κ≤C-1 by dsimp [C]; linarith [le_max_right (1:ℝ) (2*M/κ)])
    nlinarith
  obtain ⟨q0,hq0⟩ := exists_nat_ge C
  have hq0one : 1≤(q0:ℝ) := hC.trans hq0
  have hq0pos : 0<q0 := by exact_mod_cast (show 0<(q0:ℝ) by linarith)
  obtain ⟨δ,hδ,hc⟩ := actualDenominatorMass_threshold_exact_cutoff hp
  have hlim := atomThreshold_tendsto_zero hp
  filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_order.1 hlim).2 δ hδ,
    (tendsto_order.1 hlim).2 _ (actual_denominator_mass_pos hp hq0one)] with X hX htδ htq
  have ht0 : 0<atomThreshold p X := by unfold atomThreshold; exact div_pos hκ (Real.rpow_pos_of_pos hX _)
  obtain ⟨K,hK⟩ := hc _ ht0 htδ
  have hqK : q0≤K := (hK q0 hq0pos).1 htq
  have hKpos : 0<K := hq0pos.trans_le hqK
  have hKR : 0<(K:ℝ) := by exact_mod_cast hKpos
  have hCK : C≤(K:ℝ) := hq0.trans (by exact_mod_cast hqK)
  have hK1 : 1≤(K:ℝ) := hC.trans hCK
  have hKone : 1≤(K:ℝ)+1 := by linarith
  have hloc (q : ℝ) (hq : C≤q) (hq1 : 1≤q) :
      (q+C/q≤X → atomThreshold p X<actualDenominatorMass p q) ∧
      (X≤q-C/q → actualDenominatorMass p q<atomThreshold p X) := by
    have hq0 : 0<q := by linarith
    have hqC : C≤q^2 := hq.trans (by nlinarith [mul_nonneg hq0.le (sub_nonneg.mpr hq1)])
    have hh := scaledAtomMass_abs_error hp hq1
    change |q^a*actualDenominatorMass p q-κ|≤M/q^2 at hh
    exact threshold_location_scalar ha hκ hq0 hX (by linarith) hCbig hqC hh
  have hinc := (hK K hKpos).2 le_rfl
  have hexc : ¬ atomThreshold p X<actualDenominatorMass p ((K:ℝ)+1) := by
    have h := not_congr (hK (K+1) (by omega))
    push_cast at h
    exact h.mpr (by omega)
  have hupper : (K:ℝ)-C/(K:ℝ)<X := by
    by_contra! hh
    exact (not_lt_of_ge hinc.le) ((hloc K hCK hK1).2 hh)
  have hlower : X<(K:ℝ)+1+C/((K:ℝ)+1) := by
    by_contra! hh
    exact hexc ((hloc ((K:ℝ)+1) (by linarith) hKone).1 hh)
  have hdiv : C/(K:ℝ)≤1 := (div_le_one hKR).2 hCK
  have hdivnext : C/((K:ℝ)+1)≤1 := (div_le_one (by positivity : 0<(K:ℝ)+1)).2 (by linarith)
  refine ⟨K,hKpos,?_,hK⟩
  rw [abs_le]
  constructor <;> linarith

#print axioms actualAtomThreshold_cutoff_bounded_distance
end SineGeneralP
