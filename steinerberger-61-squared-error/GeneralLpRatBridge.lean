/- SPDX-License-Identifier: MIT -/
import GeneralLpRatCount
import GeneralLpCycle

set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Fourier Stein61Rate

def rationalCycleReal (r : RationalCyclePoint) : ℝ := (r.1:ℝ)

theorem rationalCycleReal_injective : Function.Injective rationalCycleReal := by
  intro x y h
  exact Subtype.ext (Rat.cast_injective h)

theorem rationalCycleReal_mem (r : RationalCyclePoint) : rationalCycleReal r∈Ioc (0:ℝ) 1 := by
  unfold rationalCycleReal
  constructor
  · exact_mod_cast r.2.1
  · exact_mod_cast r.2.2

theorem prefix_resonantCycle_center_rational (M : ℕ) (r : ℝ)
    (hr : r∈prefixResonantCenters M (prefixCycleShift M) (prefixCycleShift M+1)) :
    ∃ k : RationalCyclePoint, rationalCycleReal k=r := by
  obtain ⟨hr',m,hm,k,hk⟩ := (mem_prefixResonantCenters_cycle M r).mp hr
  let q := Rat.divInt k ((m:ℤ)+1)
  have hq : (q:ℝ)=r := by
    dsimp [q]
    rw [Rat.cast_divInt,hk]
    push_cast
    field_simp
  have hmem : q∈Ioc (0:ℚ) 1 := by
    constructor
    · have h : (0:ℝ)<(q:ℝ) := by rw [hq]; exact hr'.1
      exact_mod_cast h
    · have h : (q:ℝ)≤1 := by rw [hq]; exact hr'.2
      exact_mod_cast h
  exact ⟨⟨q,hmem⟩,hq⟩

theorem centeredPrefixProfile_eq_zero_nonresonant (M : ℕ) (r y : ℝ)
    (hr : ∀ m<M, ¬modeResonant m r) : centeredPrefixProfile M r y=0 := by
  classical
  unfold centeredPrefixProfile
  have hsum : (∑ m∈Finset.range M, sineWeight m * localModeProfile m r y)=0 := by
    apply Finset.sum_eq_zero
    intro m hm
    unfold localModeProfile
    have h : ¬ ((m:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ→ℝ) := hr m (Finset.mem_range.mp hm)
    rw [if_neg h,mul_zero]
  rw [hsum,mul_zero]

def prefixRationalAtomWeight (M : ℕ) (p : ℝ) (ψ : ℝ→ℝ) (r : RationalCyclePoint) :=
  ψ (rationalCycleReal r)*(∫ y, |centeredPrefixProfile M (rationalCycleReal r) y|^p)

/-- The finite real-center sum is exactly the rationally indexed unconditional
sum, not merely a numerical approximation or list of duplicate fractions. -/
theorem prefix_cycle_sum_eq_rational_tsum (M : ℕ) (p : ℝ) (hp : 0<p) (ψ : ℝ→ℝ) :
    (∑ r∈prefixResonantCenters M (prefixCycleShift M) (prefixCycleShift M+1),
      ψ r*(∫ y, |centeredPrefixProfile M r y|^p)) =
      ∑' r : RationalCyclePoint, prefixRationalAtomWeight M p ψ r := by
  classical
  let S := prefixResonantCenters M (prefixCycleShift M) (prefixCycleShift M+1)
  let f := prefixRationalAtomWeight M p ψ
  let F : ℝ→ℝ := Function.extend rationalCycleReal f 0
  have hzero : ∀ r∉S, F r=0 := by
    intro r hr
    by_cases hex : ∃ k, rationalCycleReal k=r
    · obtain ⟨k,rfl⟩ := hex
      rw [show F (rationalCycleReal k)=f k from rationalCycleReal_injective.extend_apply f (fun _ : ℝ => 0) k]
      have hn : ∀ m<M, ¬modeResonant m (rationalCycleReal k) := by
        intro m hm hres
        apply hr
        exact (mem_prefixResonantCenters_cycle M _).mpr ⟨rationalCycleReal_mem k,m,hm,hres⟩
      unfold f prefixRationalAtomWeight
      simp [centeredPrefixProfile_eq_zero_nonresonant M _ _ hn,Real.zero_rpow hp.ne']
    · exact Function.extend_apply' f (fun _ : ℝ => 0) r hex
  rw [← tsum_extend_zero rationalCycleReal_injective f,tsum_eq_sum hzero]
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨k,hk⟩ := prefix_resonantCycle_center_rational M r hr
  rw [← hk,show F (rationalCycleReal k)=f k from rationalCycleReal_injective.extend_apply f (fun _ : ℝ => 0) k]
  rfl

/-- Dominated convergence over reduced rational labels. An explicit envelope
C/den^s with s>2 suffices for any finite-prefix profile family. -/
theorem rationalCycle_tsum_tendsto_of_denominator_bound {f : ℕ→RationalCyclePoint→ℝ}
    {g : RationalCyclePoint→ℝ} (s C : ℝ) (hs : 2<s)
    (hpoint : ∀ r, Tendsto (fun M => f M r) atTop (𝓝 (g r)))
    (hbound : ∀ M r, |f M r|≤C*(r.1.den:ℝ)^(-s)) :
    Tendsto (fun M => ∑' r, f M r) atTop (𝓝 (∑' r, g r)) := by
  have hb := (rationalCycle_den_rpow_summable s hs).mul_left C
  exact tendsto_tsum_of_dominated_convergence hb hpoint (Eventually.of_forall fun M r => by
    simpa only [Real.norm_eq_abs] using hbound M r)

#print axioms prefix_cycle_sum_eq_rational_tsum
#print axioms rationalCycle_tsum_tendsto_of_denominator_bound
end SineSquareTail
