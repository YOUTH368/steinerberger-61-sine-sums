/- SPDX-License-Identifier: MIT -/
import NatWeightedPowerCritical
import AtomThresholdPreparation
import ActualPRationalTailCount
import Mathlib.Topology.Algebra.InfiniteSum.Real
set_option warningAsError true
noncomputable section
open Filter Topology
open scoped Topology
namespace SineGeneralP

def totientMomentTerm (s : ℝ) (q : ℕ) : ℝ := weightedPowerTerm (fun q=>(Nat.totient q:ℝ)) s q

theorem totientMomentTerm_nonneg (s : ℝ) (q : ℕ) : 0≤totientMomentTerm s q :=
  weightedPowerTerm_nonneg (fun _ => Nat.cast_nonneg _) s q

theorem totientMomentTerm_summable_iff {s : ℝ} : Summable (totientMomentTerm s) ↔ 2<s := by
  have hw (q : ℕ) : 0≤(Nat.totient q:ℝ) := Nat.cast_nonneg _
  have hw' (q : ℕ) : (Nat.totient q:ℝ)≤q := by exact_mod_cast Nat.totient_le q
  have hc : 0<3/Real.pi^2 := by positivity
  exact weightedPowerTerm_summable_iff hw hw' hc totientPrefix_sharp_limit

#print axioms totientMomentTerm_summable_iff
end SineGeneralP

set_option warningAsError true
noncomputable section
open Filter Topology
open scoped Topology
namespace SineGeneralP
open SineSquareTail

def actualTotientAtomPower (p s : ℝ) (q : ℕ) : ℝ :=
  (Nat.totient q:ℝ)*(actualDenominatorMass p (q:ℝ))^s

theorem actualTotientAtomPower_nonneg (p s : ℝ) (q : ℕ) : 0≤actualTotientAtomPower p s q := by
  unfold actualTotientAtomPower actualDenominatorMass
  exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (powerMass_nonneg _ _) _)

theorem actualTotientAtomPower_comparison {p s : ℝ} (hp : 1<p) (hs : 0<s) :
    ∀ᶠ q : ℕ in atTop,
      (actualLimitingMass p/2)^s * totientMomentTerm ((2*p+1)*s) q ≤ actualTotientAtomPower p s q ∧
      actualTotientAtomPower p s q ≤ (2*actualLimitingMass p)^s * totientMomentTerm ((2*p+1)*s) q := by
  let κ := actualLimitingMass p
  let a := 2*p+1
  have hκ : 0<κ := actual_limiting_mass_pos hp
  have hlim := actualScaledDenominatorMass_tendsto hp
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_order.1 hlim).1 (κ/2) (by linarith),
    (tendsto_order.1 hlim).2 (2*κ) (by linarith)] with q hq hlo hhi
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hq
  have hqa : 0<(q:ℝ)^a := Real.rpow_pos_of_pos hq0 _
  let B := actualDenominatorMass p (q:ℝ)
  have hBlow : (κ/2)/(q:ℝ)^a≤B := (div_le_iff₀ hqa).2 (by
    simpa only [B,a,mul_comm] using hlo.le)
  have hBup : B≤(2*κ)/(q:ℝ)^a := (le_div_iff₀ hqa).2 (by
    simpa only [B,a,mul_comm] using hhi.le)
  have he (b : ℝ) (hb : 0≤b) :
      (b/(q:ℝ)^a)^s=b^s*(q:ℝ)^(-(a*s)) := by
    rw [Real.div_rpow hb hqa.le,← Real.rpow_mul hq0.le,div_eq_mul_inv,
      Real.rpow_neg hq0.le]
  have hl := Real.rpow_le_rpow (by positivity : 0≤(κ/2)/(q:ℝ)^a) hBlow hs.le
  have hu := Real.rpow_le_rpow ((by positivity : 0≤(κ/2)/(q:ℝ)^a).trans hBlow) hBup hs.le
  rw [he _ (by positivity)] at hl
  rw [he _ (by positivity)] at hu
  unfold actualTotientAtomPower totientMomentTerm
  constructor
  · change (κ/2)^s * ((Nat.totient q:ℝ)*(q:ℝ)^(-(a*s))) ≤ (Nat.totient q:ℝ)*B^s
    calc
      _ = (Nat.totient q:ℝ)*((κ/2)^s*(q:ℝ)^(-(a*s))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
  · change (Nat.totient q:ℝ)*B^s ≤ (2*κ)^s*((Nat.totient q:ℝ)*(q:ℝ)^(-(a*s)))
    calc
      _ ≤ (Nat.totient q:ℝ)*((2*κ)^s*(q:ℝ)^(-(a*s))) := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
      _ = _ := by ring

theorem actualTotientAtomPower_summable_iff {p s : ℝ} (hp : 1<p) (hs : 0<s) :
    Summable (actualTotientAtomPower p s) ↔ 2<(2*p+1)*s := by
  let a := (2*p+1)*s
  let κ := actualLimitingMass p
  have hκ : 0<κ := actual_limiting_mass_pos hp
  obtain ⟨N,hN⟩ := eventually_atTop.1 (actualTotientAtomPower_comparison hp hs)
  let f := actualTotientAtomPower p s
  let g := totientMomentTerm a
  have hL : 0<(κ/2)^s := Real.rpow_pos_of_pos (by positivity) _
  have hU : 0<(2*κ)^s := Real.rpow_pos_of_pos (by positivity) _
  constructor
  · intro hF
    have hh := (summable_nat_add_iff N).2 hF
    have hG : Summable (fun q : ℕ => (κ/2)^s*g (q+N)) := hh.of_nonneg_of_le
      (fun q => mul_nonneg hL.le (totientMomentTerm_nonneg _ _))
      (fun q => (hN (q+N) (by omega)).1)
    have hG' : Summable (fun q : ℕ => g (q+N)) := (summable_mul_left_iff hL.ne').1 hG
    exact totientMomentTerm_summable_iff.1 ((summable_nat_add_iff N).1 hG')
  · intro h
    have hG : Summable g := totientMomentTerm_summable_iff.2 h
    have hG' := ((summable_nat_add_iff N).2 hG).mul_left ((2*κ)^s)
    have hF : Summable (fun q : ℕ => f (q+N)) := hG'.of_nonneg_of_le
      (fun q => actualTotientAtomPower_nonneg _ _ _)
      (fun q => (hN (q+N) (by omega)).2)
    exact (summable_nat_add_iff N).1 hF

#print axioms actualTotientAtomPower_comparison
#print axioms actualTotientAtomPower_summable_iff
end SineGeneralP

set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped Topology
namespace SineSquareTail
open SineGeneralP

def actualRationalAtomPower (p s : ℝ) (r : RationalCyclePoint) : ℝ :=
  (actualDenominatorMass p (r.1.den:ℝ))^s

theorem actualRationalAtomPower_nonneg (p s : ℝ) (r : RationalCyclePoint) :
    0≤actualRationalAtomPower p s r := by
  unfold actualRationalAtomPower actualDenominatorMass
  exact Real.rpow_nonneg (powerMass_nonneg _ _) _

theorem actualRationalAtomPower_fiber_tsum (p s : ℝ) (q : ℕ) :
    (∑' r : rationalDenFiber q,actualRationalAtomPower p s r.1)=actualTotientAtomPower p s q := by
  rw [← (rationalDenFiberEquiv q).symm.tsum_eq]
  have he (a : ↥(rationalDenNumerators q)) :
      actualRationalAtomPower p s ((rationalDenFiberEquiv q).symm a).1 =
        (actualDenominatorMass p (q:ℝ))^s := by
    unfold actualRationalAtomPower
    rw [((rationalDenFiberEquiv q).symm a).2]
  simp_rw [he,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  unfold actualTotientAtomPower rationalDenNumerators
  rw [Nat.filter_coprime_Ico_eq_totient q 1]

theorem actualRationalAtomPower_summable_iff {p s : ℝ} (hp : 1<p) (hs : 0<s) :
    Summable (actualRationalAtomPower p s) ↔ 2<(2*p+1)*s := by
  let sets (q : ℕ) := {r : RationalCyclePoint | r.1.den=q}
  have hsets : ∀ r : RationalCyclePoint,∃! q : ℕ,r∈sets q := by
    intro r
    refine ⟨r.1.den,rfl,?_⟩
    intro q h
    exact h.symm
  have hpart := summable_partition (actualRationalAtomPower_nonneg p s) hsets
  have hfin : ∀ q : ℕ,Summable (fun r : sets q => actualRationalAtomPower p s r.1) := by
    intro q
    let _ : Fintype (rationalDenFiber q) := Fintype.ofEquiv ↥(rationalDenNumerators q) (rationalDenFiberEquiv q).symm
    change Summable (fun r : rationalDenFiber q => actualRationalAtomPower p s r.1)
    exact (hasSum_fintype _).summable
  rw [hpart]
  simp_rw [and_iff_right hfin]
  have hq (q : ℕ) : (∑' r : sets q,actualRationalAtomPower p s r.1)=actualTotientAtomPower p s q :=
    actualRationalAtomPower_fiber_tsum p s q
  simp_rw [hq]
  exact actualTotientAtomPower_summable_iff hp hs

#print axioms actualRationalAtomPower_fiber_tsum
#print axioms actualRationalAtomPower_summable_iff
end SineSquareTail

/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
noncomputable section
open Filter Topology Set
open scoped Topology
namespace SineSquareTail
open SineGeneralP

def atomTotalMass (p : ℝ) : ℝ :=
  ∑' r : RationalCyclePoint, actualDenominatorMass p (r.1.den:ℝ)

def probabilityAtomMass (p : ℝ) (r : RationalCyclePoint) : ℝ :=
  actualDenominatorMass p (r.1.den:ℝ) / atomTotalMass p

theorem rawAtoms_summable {p : ℝ} (hp : 1<p) :
    Summable (fun r : RationalCyclePoint => actualDenominatorMass p (r.1.den:ℝ)) := by
  have h := (actualRationalAtomPower_summable_iff hp (by norm_num : (0:ℝ)<1)).2 (by linarith : 2<(2*p+1)*1)
  change Summable (fun r : RationalCyclePoint => (actualDenominatorMass p (r.1.den:ℝ))^(1:ℝ)) at h
  simpa only [Real.rpow_one] using h

theorem rawAtom_pos {p : ℝ} (hp : 1<p) (r : RationalCyclePoint) :
    0 < actualDenominatorMass p (r.1.den:ℝ) := by
  apply actual_denominator_mass_pos hp
  exact_mod_cast Rat.den_pos r.1

theorem atomTotalMass_pos {p : ℝ} (hp : 1<p) : 0<atomTotalMass p := by
  let r : RationalCyclePoint := ⟨1, by norm_num [Set.mem_Ioc]⟩
  exact (rawAtom_pos hp r).trans_le ((rawAtoms_summable hp).le_tsum r (fun s _ => (rawAtom_pos hp s).le))

theorem probabilityAtomMass_pos {p : ℝ} (hp : 1<p) (r : RationalCyclePoint) :
    0 < probabilityAtomMass p r :=
  div_pos (rawAtom_pos hp r) (atomTotalMass_pos hp)

theorem probabilityAtomMass_le_one {p : ℝ} (hp : 1<p) (r : RationalCyclePoint) :
    probabilityAtomMass p r ≤ 1 :=
  (div_le_one (atomTotalMass_pos hp)).2 ((rawAtoms_summable hp).le_tsum r (fun s _ => (rawAtom_pos hp s).le))

theorem probabilityAtomMass_hasSum_one {p : ℝ} (hp : 1<p) :
    HasSum (probabilityAtomMass p) 1 := by
  have h := (rawAtoms_summable hp).hasSum.div_const (atomTotalMass p)
  change HasSum (probabilityAtomMass p) (atomTotalMass p / atomTotalMass p) at h
  simpa only [div_self (atomTotalMass_pos hp).ne'] using h

theorem probabilityAtomPower_summable_iff_positive {p s : ℝ} (hp : 1<p) (hs : 0<s) :
    Summable (fun r : RationalCyclePoint => (probabilityAtomMass p r)^s) ↔
      2<(2*p+1)*s := by
  have he (r : RationalCyclePoint) :
      (probabilityAtomMass p r)^s =
      (actualRationalAtomPower p s r)/(atomTotalMass p)^s := by
    unfold probabilityAtomMass actualRationalAtomPower
    exact Real.div_rpow (rawAtom_pos hp r).le (atomTotalMass_pos hp).le _
  simp_rw [he]
  rw [summable_div_const_iff (Real.rpow_pos_of_pos (atomTotalMass_pos hp) s).ne']
  exact actualRationalAtomPower_summable_iff hp hs

theorem probabilityAtomPower_summable_iff {p s : ℝ} (hp : 1<p) :
    Summable (fun r : RationalCyclePoint => (probabilityAtomMass p r)^s) ↔
      2<(2*p+1)*s := by
  by_cases hs : 0<s
  · exact probabilityAtomPower_summable_iff_positive hp hs
  have hs0 : s≤0 := le_of_not_gt hs
  have ha : 0<2*p+1 := by linarith
  have ht : 0<1/(2*p+1) := one_div_pos.mpr ha
  have hnot : ¬ Summable (fun r : RationalCyclePoint => (probabilityAtomMass p r)^(1/(2*p+1))) := by
    rw [probabilityAtomPower_summable_iff_positive hp ht]
    have he : (2*p+1)*(1/(2*p+1))=1 := by field_simp
    rw [he]
    norm_num
  constructor
  · intro h
    exfalso
    apply hnot
    apply h.of_nonneg_of_le (fun r => Real.rpow_nonneg (probabilityAtomMass_pos hp r).le _)
    intro r
    exact Real.rpow_le_rpow_of_exponent_ge (probabilityAtomMass_pos hp r)
      (probabilityAtomMass_le_one hp r) (hs0.trans ht.le)
  · intro h
    exfalso
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le hs0]

theorem probabilityAtom_entropy_summable {p : ℝ} (hp : 1<p) :
    Summable (fun r : RationalCyclePoint => -(probabilityAtomMass p r)*Real.log (probabilityAtomMass p r)) := by
  have hs : 2<(2*p+1)*(2/3:ℝ) := by linarith
  have h := (probabilityAtomPower_summable_iff hp).2 hs
  apply (h.mul_left 3).of_nonneg_of_le
  · intro r
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (probabilityAtomMass_pos hp r).le)
      (Real.log_nonpos (probabilityAtomMass_pos hp r).le (probabilityAtomMass_le_one hp r))
  · intro r
    let x := probabilityAtomMass p r
    have hx : 0<x := probabilityAtomMass_pos hp r
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (-(1/3:ℝ)))
    rw [Real.log_rpow hx] at hlog
    have hle : -Real.log x ≤ 3*x^(-(1/3:ℝ)) := by linarith
    calc
      -(probabilityAtomMass p r)*Real.log (probabilityAtomMass p r) = x*(-Real.log x) := by dsimp [x]; ring
      _ ≤ x*(3*x^(-(1/3:ℝ))) := mul_le_mul_of_nonneg_left hle hx.le
      _ = 3*x^(2/3:ℝ) := by
        calc
          x*(3*x^(-(1/3:ℝ))) = 3*(x^(1:ℝ)*x^(-(1/3:ℝ))) := by rw [Real.rpow_one]; ring
          _ = _ := by rw [← Real.rpow_add hx]; norm_num

#print axioms probabilityAtomMass_hasSum_one
#print axioms probabilityAtomPower_summable_iff
#print axioms probabilityAtom_entropy_summable
end SineSquareTail

