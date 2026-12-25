/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticExcessProxyGap
import NormalizedQuarticPhaseThreeMargin
import NormalizedQuarticFiniteProxyBridge
import ActualQuarticNormalizedFiniteSymmetry
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail Stein61 Stein61Rate SingleModeSuperquadratic NormalizedQuarticGap

/-- Exact actual finite normalized residue LP comparison, once bounds for
the actual phase-three corrections are supplied. No infinite limit yet. -/
theorem actual_grid_phase_three_gap_of_proxy_bounds (S : Finset ℕ) (w:ℕ→ℝ) (Q : ℕ)
    (hS : ∀ m∈S,0 < m)
    (X : ℝ→ℝ) (b c : ℝ)
    (hs : proxySpecial⊆rationalGrid Q)
    (h0 : 0∈rationalGrid Q)
    (hν : ∀ r∈rationalGrid Q,
      0≤finiteGridAtomProbability S w Q r)
    (hνsum : (∑ r∈rationalGrid Q,
      finiteGridAtomProbability S w Q r)=1)
    (hB : ∀ r∈rationalGrid Q,
      0≤finiteGridPhaseCorrection S w Q 0 r)
    (hX : ∀ r∈rationalGrid Q,0≤X r)
    (hb:(560:ℝ)/1000000≤b) (hc:(308:ℝ)/10000000≤c)
    (hM : 0 < gridTotalAtomMass S w Q 4)
    (hMbar : gridTotalAtomMass S w Q 4≤Mbar)
    (hI : 0≤∑ r∈rationalGrid Q,
      gridNormalizedFirstMoment S w Q 4 r)
    (hBs : let B := finiteGridPhaseCorrection S w Q 0
      B (1/2)=b ∧ B (1/3)=c ∧ B (2/3)=c)
    (hDs : let D := finiteGridPhaseCorrection S w Q 3;
      (-D (1/2)=b ∧ -D (1/3)= -c ∧ -D (2/3)= -c))
    (hD : ∀ r∈rationalGrid Q,
      |finiteGridPhaseCorrection S w Q 3 r|≤
        finiteGridPhaseCorrection S w Q 0 r+X r)
    (hBbar : (∑ r∈rationalGrid Q,
      finiteGridPhaseCorrection S w Q 0 r)≤Bbar)
    (hXbar : (∑ r∈rationalGrid Q,X r)≤X3bar)
    (hEbar : originMean (rationalGrid Q)
      (finiteGridAtomProbability S w Q)≤Ebar) :
    maxPhaseThreeGap≤LPOptimal false (rationalGrid Q) (gridNormalizedMassCorrection S w Q 0 4)
      (∑ r∈rationalGrid Q,gridNormalizedFirstMoment S w Q 4 r) -
      LPOptimal false (rationalGrid Q) (gridNormalizedMassCorrection S w Q 3 4)
      (∑ r∈rationalGrid Q,gridNormalizedFirstMoment S w Q 4 r) := by
  let s:=rationalGrid Q
  let ν:=finiteGridAtomProbability S w Q
  let B:=finiteGridPhaseCorrection S w Q 0
  let D:=finiteGridPhaseCorrection S w Q 3
  let Dneg:=fun r=> -D r
  let M:=gridTotalAtomMass S w Q 4
  let I:=∑ r∈s,gridNormalizedFirstMoment S w Q 4 r
  have hb0 : 0≤b := by linarith
  have hc0 : 0≤c := by linarith
  have he0 : 0≤originMean s ν :=
    sum_nonneg (fun r hr=>mul_nonneg (hν r hr) (circleGap_bounds r).1)
  have hDabs : ∀r∈s,|Dneg r|≤B r+X r := by
    intro r hr
    change |-D r|≤B r+X r
    rw [abs_neg]
    exact hD r hr
  have hcomp := normalized_maxLP_proxy_gap_excess s ν B Dneg X b c M I hs h0
    hν hνsum hB hX hb0 hc0 hM hI hBs hDs hDabs
  have hgap := max_phase_three_gap_of_bounds b c _ _ _ M _ _
    hb hc (sum_nonneg hX) hXbar (sum_nonneg hB) hBbar he0 hEbar hM hMbar hcomp
  have hneg : LPOptimal false s (proxyCoeff s ν D M) I=LPOptimal false s (proxyCoeff s ν Dneg M) I := by
    apply LPOptimal_eq_of_c_neg
    intro r hr
    unfold proxyCoeff Dneg
    rw [Finset.sum_neg_distrib]
    ring
  rw [←hneg] at hgap
  have hbridge (j:ℕ) : gridNormalizedMassCorrection S w Q j 4 =
      proxyCoeff s ν (finiteGridPhaseCorrection S w Q j) M := by
    funext r
    exact finiteGridNormalized_phase_bridge _ _ _ j hS hM r
  rw [hbridge 0,hbridge 3]
  exact hgap
#print axioms actual_grid_phase_three_gap_of_proxy_bounds
end SineResonance
