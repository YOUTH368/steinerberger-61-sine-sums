/- SPDX-License-Identifier: MIT -/
import SharpRationalCircleTransport
import SharpRationalParametricTest
import SharpPrefixMassDirect
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

def sharpRationalPrefixTargetConst (p : ℝ) : ℝ :=
  sharpMassConst^p*(∑' r : RationalCyclePoint,(r.1.den:ℝ)^(-(2*p+1)))

theorem sharpRationalPrefixTargetConst_nonneg (p : ℝ) :
    0≤ sharpRationalPrefixTargetConst p :=
  mul_nonneg (Real.rpow_nonneg sharpMassConst_nonneg _) (tsum_nonneg fun _=>Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Exact rational-group tests, after periodic circle transport, differ
from the finite-prefix atom law by the sum of integrated profile errors.
The denominator mass sum is independent of the cutoff M. -/
theorem sharpRationalPrefixTargetAggregate (n M : ℕ) (hn : 2≤n)
    (hmidpoint : ∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 →
      |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤ sharpGroupMidpointConst/(n:ℝ))
    (p : ℝ) (hp : 1<p) (K : ℝ→ℝ)
    (hK : ∀ t≠0, min ((sharpGroupEnvelope p t)^(p-1)/(n:ℝ)) ((sharpGroupEnvelope p t)^p)≤K t ∧
      min 1 (|t|/(n:ℝ))*(sharpGroupEnvelope p t)^p≤K t)
    (hKI : Integrable K) (hK0 : 0≤∫ t,K t)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hper : Function.Periodic ψ 1)
    (G L : ℝ) (hG : 0≤G) (hL : 0≤L) (hb : ∀ x,|ψ x|≤G)
    (hLip : ∀ x z,|ψ x-ψ z|≤L*|x-z|) :
    abs ((∑ r∈adaptiveCenters M,(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*
      |sharpGroupValue n (sharpPositivePrefix M) sharpFourierWeight
        (Int.fract (rationalCycleReal r)) x|^p))-
      ∑' r : RationalCyclePoint,prefixRationalAtomWeight M p ψ r)≤
      ((G*p*sharpGroupMidpointConst+2*G+L)*(∫ t,K t))*sharpRationalPrefixTargetConst p := by
  classical
  let P := sharpPositivePrefix M
  let w := sharpFourierWeight
  let S := adaptiveCenters M
  let U (r : RationalCyclePoint) := (n:ℝ)*(∫ x in (0:ℝ)..1,
    ψ x*|sharpGroupValue n P w (Int.fract (rationalCycleReal r)) x|^p)
  let V (r : RationalCyclePoint) := prefixRationalAtomWeight M p ψ r
  let C := G*p*sharpGroupMidpointConst+2*G+L
  have hC : 0≤C := by unfold C;have h := sharpGroupMidpointConst_ge_two;positivity
  have hP : ∀ a∈P,0<a := fun a ha=>(sharpPositivePrefix_mem M a).mp ha |>.1
  have hw : ∀ a∈P,0≤w a := fun a _=>sharpPrefix_weight_nonneg a
  have h2 (r : RationalCyclePoint) (_hr : r∈S) :
      |U r-V r|≤C*(sharpRationalMass P w r.1.den)^p/(r.1.den:ℝ)*(∫ t,K t) := by
    unfold U V prefixRationalAtomWeight
    rw [sharpRationalGroup_integral_transport n (by omega) P w r hP p (by linarith) ψ hper]
    have ht := sharpRationalWeightedProfile_test_discrepancy n hn hmidpoint P w r.1.den (Rat.den_pos _) hP hw p hp K hK hKI ψ hψ G L hG hL hb hLip (rationalCycleReal r)
    simp_rw [show ∀y,sharpRationalLimit P w r.1.den y=-centeredPrefixProfile M (rationalCycleReal r) y from sharpPrefix_rational_limit M r,abs_neg] at ht
    exact ht
  rw [prefixRationalAtomWeight_tsum_eq_adaptiveCenters M p (by linarith) ψ]
  change |(∑ r∈S,U r)-(∑ r∈S,V r)|≤_
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ r∈S,|U r-V r| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ r∈S,C*(sharpRationalMass P w r.1.den)^p/(r.1.den:ℝ)*(∫ t,K t) :=
      Finset.sum_le_sum h2
    _ = (C*(∫ t,K t))*∑ r∈S,(sharpRationalMass P w r.1.den)^p/(r.1.den:ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sharpPrefix_rationalMass_power_sum M S p hp) (mul_nonneg hC hK0)

#print axioms sharpRationalPrefixTargetAggregate
end SineSquareTail
