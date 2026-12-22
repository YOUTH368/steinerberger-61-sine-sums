/- SPDX-License-Identifier: MIT -/
import AtomMassMonotone
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ENNReal Topology
namespace SineGeneralP
open SineSquareTail

theorem actualDenominatorMass_nat_tendsto_zero {p : ℝ} (hp : 1<p) :
    Tendsto (fun q : ℕ => actualDenominatorMass p (q:ℝ)) atTop (𝓝 0) := by
  let C := ‖(cosTailErrorProfile_memLp p hp).toLp cosTailErrorProfile‖
  let D := ((2*Real.pi/9)*C)^p
  let r := 2*p+1
  have hr : 0<r := by dsimp [r]; linarith
  have hzero := ((tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop).const_mul D
  rw [mul_zero] at hzero
  apply squeeze_zero_norm' _ hzero
  filter_upwards [eventually_gt_atTop 0] with q hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hq0 : (0:ℝ)≤q := Nat.cast_nonneg q
  have h := kernel_denominator_mass_upper hp.le hq1 _ (cosTailErrorProfile_memLp p hp)
  change actualDenominatorMass p (q:ℝ)≤D/(q:ℝ)^r at h
  rw [Real.norm_eq_abs,abs_of_nonneg (actual_denominator_mass_pos hp hq1).le]
  change actualDenominatorMass p (q:ℝ)≤D*(q:ℝ)^(-r)
  rw [Real.rpow_neg hq0]
  exact h.trans_eq (by ring)

private theorem finite_positive_uniform_lower (f : ℕ→ℝ)
    (hpos : ∀ q : ℕ,0<q → 0<f q) (N : ℕ) :
    ∃ ε : ℝ,0<ε ∧ ∀ q : ℕ,0<q → q≤N → ε≤f q := by
  induction N with
  | zero => exact ⟨1,by norm_num,fun q hq hq' => False.elim (by omega)⟩
  | succ N ih =>
    obtain ⟨ε,hε,hf⟩ := ih
    refine ⟨min ε (f (N+1)),lt_min hε (hpos _ (Nat.succ_pos N)),?_⟩
    intro q hq hqN
    by_cases hq' : q≤N
    · exact (min_le_left _ _).trans (hf q hq hq')
    · have he : q=N+1 := by omega
      rw [he]
      exact min_le_right _ _

/-- A positive sequence tending to zero and decreasing after some index
has an initial-segment upper-threshold set for every sufficiently small
positive threshold. -/
theorem positive_eventually_decreasing_cutoff (f : ℕ→ℝ)
    (hpos : ∀ q : ℕ,0<q → 0<f q)
    (hdec : ∀ᶠ q : ℕ in atTop,f (q+1)≤f q)
    (hzero : Tendsto f atTop (𝓝 0)) :
    ∃ δ : ℝ,0<δ ∧ ∀ t : ℝ,0<t → t<δ → ∃ K : ℕ,
      ∀ q : ℕ,0<q → (t<f q ↔ q≤K) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 hdec
  have hmono : AntitoneOn f (Ici N) := antitoneOn_nat_Ici_of_succ_le hN
  obtain ⟨δ,hδ,hδlow⟩ := finite_positive_uniform_lower f hpos N
  refine ⟨δ,hδ,?_⟩
  intro t ht htδ
  have hsmall := (tendsto_order.1 hzero).2 t ht
  obtain ⟨Q,hQ⟩ := eventually_atTop.1 hsmall
  have hex : ∃ q : ℕ,0<q ∧ f q≤t := by
    refine ⟨max Q 1,by omega,(hQ _ (le_max_left _ _)).le⟩
  let k := Nat.find hex
  have hk : 0<k ∧ f k≤t := Nat.find_spec hex
  have hkN : N<k := by
    by_contra! h
    have hh := hδlow k hk.1 h
    linarith [hk.2]
  refine ⟨k-1,fun q hq => ?_⟩
  constructor
  · intro hh
    by_contra! hqk
    have hkq : k≤q := by omega
    have hqN : N≤q := hkN.le.trans hkq
    have h := hmono hkN.le hqN hkq
    linarith [hk.2]
  · intro hqk
    by_contra! hh
    have h := Nat.find_min' hex (show 0<q ∧ f q≤t from ⟨hq,hh⟩)
    change k≤q at h
    omega

/-- Actual rational atom masses: at every sufficiently small positive mass
threshold, the reduced denominators of all larger-mass atoms form exactly an
initial segment of the positive integers. -/
theorem actualDenominatorMass_threshold_exact_cutoff {p : ℝ} (hp : 1<p) :
    ∃ δ : ℝ,0<δ ∧ ∀ t : ℝ,0<t → t<δ → ∃ K : ℕ,
      ∀ q : ℕ,0<q → (t<actualDenominatorMass p (q:ℝ) ↔ q≤K) := by
  let f (q : ℕ) := actualDenominatorMass p (q:ℝ)
  have hpos (q : ℕ) (hq : 0<q) : 0<f q :=
    actual_denominator_mass_pos hp (by exact_mod_cast hq)
  have hdecr := (tendsto_natCast_atTop_atTop.eventually
    (actualDenominatorMass_eventually_decreasing hp))
  have hdec : ∀ᶠ q : ℕ in atTop,f (q+1)≤f q := by
    filter_upwards [hdecr] with q hq
    simpa only [f,Nat.cast_add,Nat.cast_one] using hq.le
  exact positive_eventually_decreasing_cutoff f hpos hdec (actualDenominatorMass_nat_tendsto_zero hp)

#print axioms positive_eventually_decreasing_cutoff
#print axioms actualDenominatorMass_threshold_exact_cutoff
end SineGeneralP
