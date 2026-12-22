/- SPDX-License-Identifier: MIT -/
import ActualPRationalTailCount
import TotientSummatory
import AtomThresholdExactCutoff
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Topology
namespace SineSquareTail
open SineGeneralP

abbrev RationalDenPrefix (N : ℕ) := {r : RationalCyclePoint // r.1.den≤N}

def rationalDenPrefixEquiv (N : ℕ) : RationalDenPrefix N ≃ Σ q : Fin (N+1), rationalDenFiber q where
  toFun r := ⟨⟨r.1.1.den,Nat.lt_succ_of_le r.2⟩,⟨r.1,rfl⟩⟩
  invFun z := ⟨z.2.1,by
    have hz := z.2.2
    rw [hz]
    exact Nat.le_of_lt_succ z.1.2⟩
  left_inv r := by rfl
  right_inv z := by
    rcases z with ⟨⟨q,hq⟩,⟨r,hr⟩⟩
    dsimp at hr
    subst q
    rfl

theorem rationalDenPrefix_finite (N : ℕ) : Finite (RationalDenPrefix N) := by
  let (q : Fin (N+1)) : Fintype (rationalDenFiber q) :=
    Fintype.ofEquiv ↥(rationalDenNumerators q) (rationalDenFiberEquiv q).symm
  exact Finite.of_injective _ (rationalDenPrefixEquiv N).injective

theorem rationalDenPrefix_count_eq_totient (N : ℕ) :
    (Nat.card (RationalDenPrefix N):ℝ)=totientPrefix N := by
  let (q : Fin (N+1)) : Fintype (rationalDenFiber q) :=
    Fintype.ofEquiv ↥(rationalDenNumerators q) (rationalDenFiberEquiv q).symm
  rw [Nat.card_congr (rationalDenPrefixEquiv N),Nat.card_eq_fintype_card,Fintype.card_sigma]
  have h (q : Fin (N+1)) : Fintype.card (rationalDenFiber q)=Nat.totient q := by
    rw [← Nat.card_eq_fintype_card,rationalDenFiber_card]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range]
  unfold totientPrefix
  push_cast
  rfl


abbrev RationalAtomAboveThreshold (p t : ℝ) :=
  {r : RationalCyclePoint // t<actualDenominatorMass p (r.1.den:ℝ)}

def rationalAtomSmallWeight (p t : ℝ) (r : RationalCyclePoint) : ℝ :=
  if actualDenominatorMass p (r.1.den:ℝ)≤t then actualDenominatorMass p (r.1.den:ℝ) else 0

/-- For sufficiently small mass thresholds, both the number of larger atoms
and total mass of the remaining atoms are exactly denominator-prefix and
denominator-tail quantities with the same cutoff K. -/
theorem rationalAtomThreshold_exact_identities {p : ℝ} (hp : 1<p) :
    ∃ δ : ℝ,0<δ ∧ ∀ t : ℝ,0<t → t<δ → ∃ K : ℕ,
      Finite (RationalAtomAboveThreshold p t) ∧
      (Nat.card (RationalAtomAboveThreshold p t):ℝ)=totientPrefix K ∧
      (∑' r : RationalCyclePoint,rationalAtomSmallWeight p t r)
       =∑' r : RationalCyclePoint,rationalCycleTailWeight p K r := by
  obtain ⟨δ,hδ,hcut⟩ := actualDenominatorMass_threshold_exact_cutoff hp
  refine ⟨δ,hδ,?_⟩
  intro t ht htδ
  obtain ⟨K,hK⟩ := hcut t ht htδ
  let e : RationalAtomAboveThreshold p t ≃ RationalDenPrefix K :=
    { toFun := fun r => ⟨r.1,(hK r.1.1.den (Rat.den_pos r.1.1)).mp r.2⟩
      invFun := fun r => ⟨r.1,(hK r.1.1.den (Rat.den_pos r.1.1)).mpr r.2⟩
      left_inv := by intro r; rfl
      right_inv := by intro r; rfl }
  let : Finite (RationalDenPrefix K) := rationalDenPrefix_finite K
  refine ⟨K,Finite.of_injective e e.injective,?_,?_⟩
  · rw [Nat.card_congr e,rationalDenPrefix_count_eq_totient]
  · apply tsum_congr
    intro r
    unfold rationalAtomSmallWeight rationalCycleTailWeight
    by_cases h : r.1.den≤K
    · have hh := (hK r.1.den (Rat.den_pos r.1)).mpr h
      rw [if_neg (not_le_of_gt hh),if_neg (not_lt_of_ge h)]
    · have hh := not_lt.mp (mt (hK r.1.den (Rat.den_pos r.1)).mp h)
      rw [if_pos hh,if_pos (not_le.mp h)]

#print axioms rationalDenPrefix_count_eq_totient
#print axioms rationalAtomThreshold_exact_identities
end SineSquareTail
