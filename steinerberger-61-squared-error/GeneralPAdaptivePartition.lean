/- SPDX-License-Identifier: MIT -/
import AdaptiveOuterGap
import GeneralLpPrefixIntegrable
set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

/-- Rational representatives in the lifted period of denominator at most M
form a finite set, by the injective numerator/denominator code. -/
theorem adaptiveCenters_finite (M : ℕ) :
    ({r : RationalCyclePoint | r.1.den≤ M} : Set RationalCyclePoint).Finite := by
  classical
  let T : Finset (Σ q : ℕ,Fin (q+1)) :=
    (Finset.range (M+1)).sigma (fun q => Finset.univ)
  apply (T.finite_toSet.preimage rationalCycleCode_injective.injOn).subset
  intro r hr
  change rationalCycleCode r∈T
  simp [T,rationalCycleCode,show r.1.den≤ M from hr]

def adaptiveCenters (M : ℕ) : Finset RationalCyclePoint :=
  (adaptiveCenters_finite M).toFinset

@[simp] theorem mem_adaptiveCenters (M : ℕ) (r : RationalCyclePoint) :
    r∈adaptiveCenters M ↔ r.1.den≤ M := by
  classical
  unfold adaptiveCenters
  exact (adaptiveCenters_finite M).mem_toFinset

def adaptivePeriod (M : ℕ) : Set ℝ :=
  Ioc (prefixCycleShift M) (prefixCycleShift M+1)

def adaptiveWindowUnion (M : ℕ) : Set ℝ :=
  ⋃ r∈adaptiveCenters M,adaptiveRationalWindow M r

def adaptiveExterior (M : ℕ) : Set ℝ :=
  adaptivePeriod M \ adaptiveWindowUnion M

theorem adaptiveWindowUnion_measurableSet (M : ℕ) :
    MeasurableSet (adaptiveWindowUnion M) :=
  Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Ioc)

theorem adaptiveExterior_measurableSet (M : ℕ) :
    MeasurableSet (adaptiveExterior M) :=
  measurableSet_Ioc.diff (adaptiveWindowUnion_measurableSet M)

theorem adaptiveExterior_gap (M : ℕ) (hM : 0<M) (x : ℝ) (hx : x∈adaptiveExterior M) :
    ∀ m<M, 1/(8*(M:ℝ))≤ circleGap (((m:ℝ)+1)*x) := by
  apply adaptiveRationalWindow_outer_gap M hM x
  simpa [adaptiveExterior,adaptivePeriod,adaptiveWindowUnion] using hx

/-- Exact disjoint adaptive-window partition of the actual finite
centered-sine test integral on one whole period, with the exterior kept
separately. -/
theorem centeredErrorPrefix_adaptive_partition (n M : ℕ) (hn : 2≤n) (hM : 0<M)
    (p : ℝ) (hp : 1<p) (ψ : ℝ→ℝ) (hψ : Measurable ψ)
    (hper : Function.Periodic ψ 1) (G : ℝ) (hG : 0≤G) (hb : ∀ x, |ψ x|≤G) :
    (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*(|centeredErrorPrefix n M x|^p))=
      (∑ r∈adaptiveCenters M,(n:ℝ)*(∫ x in adaptiveRationalWindow M r,
        ψ x*(|centeredErrorPrefix n M x|^p)))+
      (n:ℝ)*(∫ x in adaptiveExterior M,ψ x*(|centeredErrorPrefix n M x|^p)) := by
  classical
  let a := prefixCycleShift M
  let S := adaptiveCenters M
  let W := adaptiveRationalWindow M
  let U := adaptiveWindowUnion M
  let D := adaptiveExterior M
  let f := fun x => ψ x*(|centeredErrorPrefix n M x|^p)
  have hab : a≤a+1 := by linarith
  have hsub : ∀ r∈S,W r⊆Ioc a (a+1) := fun r hr =>
    adaptiveRationalWindow_inside M hM r ((mem_adaptiveCenters M r).mp hr)
  have hdisj : Set.PairwiseDisjoint (↑S : Set RationalCyclePoint) W := by
    intro r hr s hs hrs
    exact adaptiveRationalWindow_disjoint M hM
      ((mem_adaptiveCenters M r).mp hr) ((mem_adaptiveCenters M s).mp hs) hrs
  have hU : MeasurableSet U := adaptiveWindowUnion_measurableSet M
  have hUsub : U⊆Ioc a (a+1) := by
    intro x hx
    simp only [U,adaptiveWindowUnion,Set.mem_iUnion] at hx
    obtain ⟨r,hr,hx'⟩ := hx
    exact hsub r hr hx'
  have hInt : IntegrableOn f (Ioc a (a+1)) volume :=
    centeredErrorPrefix_power_mul_integrableOn_Ioc n M hn p hp a (a+1) hab ψ hψ G hG hb
  have hsplit := integral_inter_add_sdiff hU hInt
  rw [Set.inter_eq_self_of_subset_right hUsub] at hsplit
  have hsum := integral_biUnion_finset S (s:=W) (fun _ _ => measurableSet_Ioc) hdisj
    (fun r hr => hInt.mono_set (hsub r hr))
  change (∫ x in U,f x)=_ at hsum
  change (∫ x in U,f x)+(∫ x in D,f x)=(∫ x in Ioc a (a+1),f x) at hsplit
  rw [hsum] at hsplit
  have hfper : Function.Periodic f 1 := by
    intro x
    dsimp [f]
    rw [hper x,centeredErrorPrefix_periodic n M x]
  have hperEq := hfper.intervalIntegral_add_eq a 0
  rw [zero_add] at hperEq
  change (n:ℝ)*(∫ x in (0:ℝ)..1,f x)=
    (∑ r∈S,(n:ℝ)*(∫ x in W r,f x))+(n:ℝ)*(∫ x in D,f x)
  rw [← hperEq,intervalIntegral.integral_of_le hab,← hsplit,mul_add,Finset.mul_sum]

/-- The finite rational atom index used by the adaptive partition contains
the complete support of the finite-prefix limiting atom measure. -/
theorem prefixRationalAtomWeight_tsum_eq_adaptiveCenters (M : ℕ) (p : ℝ)
    (hp : 0<p) (ψ : ℝ→ℝ) :
    (∑' r : RationalCyclePoint,prefixRationalAtomWeight M p ψ r)=
      ∑ r∈adaptiveCenters M,prefixRationalAtomWeight M p ψ r := by
  classical
  apply tsum_eq_sum
  intro r hr
  have hden : ¬r.1.den≤ M := fun hd => hr ((mem_adaptiveCenters M r).mpr hd)
  have hn : ∀ m<M,¬modeResonant m (rationalCycleReal r) := by
    intro m hm hres
    have hd := (modeResonant_rat_iff m r.1).mp hres
    exact hden ((Nat.le_of_dvd (Nat.succ_pos m) hd).trans (Nat.succ_le_of_lt hm))
  unfold prefixRationalAtomWeight
  simp [centeredPrefixProfile_eq_zero_nonresonant M _ _ hn,Real.zero_rpow hp.ne']

#print axioms adaptiveCenters_finite
#print axioms adaptiveExterior_gap
#print axioms centeredErrorPrefix_adaptive_partition
#print axioms prefixRationalAtomWeight_tsum_eq_adaptiveCenters
end SineSquareTail
