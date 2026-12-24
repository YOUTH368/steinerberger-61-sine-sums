/- SPDX-License-Identifier: MIT -/
import ActualFiniteModeGridRemainder
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology BigOperators Interval ENNReal
namespace SineResonance
open SineSquareTail Stein61Rate Stein61 Stein61Fourier SingleModeSuperquadratic

def gridRootIndex (Q : ℕ) (r : ℝ) : ℕ := ⌊(Q:ℝ)*r⌋₊

theorem gridRootIndex_center (Q h : ℕ) (hQ : 0<Q) :
    gridRootIndex Q (rationalCenter Q h)=h := by
  have hQ' : (Q:ℝ)≠0 := by exact_mod_cast hQ.ne'
  unfold gridRootIndex rationalCenter
  rw [show (Q:ℝ)*((h:ℝ)/(Q:ℝ))=(h:ℝ) by field_simp,Nat.floor_natCast]

theorem gridRootIndex_eq (Q : ℕ) (hQ : 0<Q) (r : ℝ) (hr : r∈rationalGrid Q) :
    rationalCenter Q (gridRootIndex Q r)=r := by
  obtain ⟨h,hh,rfl⟩ := (rationalGrid_mem Q r).1 hr
  rw [gridRootIndex_center Q h hQ]

def gridProfile (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ) (r y : ℝ) : ℝ :=
    finiteModeProfile S b Q (gridRootIndex Q r) y
def gridCorrection (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (r y : ℝ) : ℝ :=
    finiteModeCorrection S b Q (gridRootIndex Q r) j y
def gridAtomMass (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ) (p r : ℝ) : ℝ :=
    ∫ y,|gridProfile S b Q r y|^p
def gridMassCorrection (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (p r : ℝ) : ℝ :=
    ∫ y,(p* |gridProfile S b Q r y|^(p-2)*gridProfile S b Q r y)*gridCorrection S b Q j r y
def gridFirstMoment (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ) (p r : ℝ) : ℝ :=
    ∫ y,|y| * |gridProfile S b Q r y|^p

def gridSource (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (p δ : ℝ) (k : ℕ) (r : ℝ) : Measure ℝ :=
    finiteModeCellMeasure S b (Q*k+j) p r δ
def gridTransport (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (p δ : ℝ) (k : ℕ) (r : ℝ) : Measure ℝ :=
    ((Q*k+j:ℕ):ℝ≥0∞) • gridSource S b Q j p δ k r
def gridSignedMass (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (p δ : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
    ((Q*k+j:ℕ):ℝ)*((gridSource S b Q j p δ k r).real univ-gridAtomMass S b Q p r)

def gridActualDiscrepancy (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (p : ℝ) (k : ℕ) (ψ : ℝ→ℝ) : ℝ :=
    ((Q*k+j:ℕ):ℝ)*(((Q*k+j:ℕ):ℝ)*(∫ x in (0:ℝ)..1,ψ x* |finiteModeTail S b (Q*k+j) x|^p)-
      ∑ r∈rationalGrid Q,gridAtomMass S b Q p r*ψ r)

theorem gridTransport_integrable (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (hm : ∀ m∈S,0<m)
    (p δ : ℝ) (hp : 0<p) (hδ : 0≤δ) (k : ℕ) (r : ℝ) :
    Integrable (fun x=>|x-r|) (gridTransport S b Q j p δ k r) := by
  unfold gridTransport gridSource
  exact (finiteModeCellMeasure_distance_integrable S b (Q*k+j) hm p r δ hp hδ).smul_measure (ENNReal.natCast_ne_top _)

theorem gridSignedMass_tendsto (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (hQ : 0<Q)
    (hm : ∀ m∈S,0<m) (p δ : ℝ) (hp : 2<p) (hδ : 0<δ) (hδ2 : δ≤1/2)
    (hsmall : ∀ m∈S,(m:ℝ)*δ≤1/(2*(Q:ℝ))) (r : ℝ) (hr : r∈rationalGrid Q) :
    Tendsto (fun k=>gridSignedMass S b Q j p δ k r) atTop (𝓝 (gridMassCorrection S b Q j p r)) := by
  obtain ⟨h,hh,rfl⟩ := (rationalGrid_mem Q r).1 hr
  unfold gridSignedMass gridMassCorrection gridAtomMass gridProfile gridCorrection gridSource
  rw [gridRootIndex_center Q h hQ]
  exact rationalCellSource_mass_correction S b Q h j hQ hm p δ hp hδ hδ2 hsmall

theorem gridTransport_moment_tendsto (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (hQ : 0<Q)
    (hm : ∀ m∈S,0<m) (p δ : ℝ) (hp : 2<p) (hδ : 0<δ) (hδ2 : δ≤1/2)
    (hsmall : ∀ m∈S,(m:ℝ)*δ≤1/(2*(Q:ℝ))) (r : ℝ) (hr : r∈rationalGrid Q) :
    Tendsto (fun k=>localCellMoment (gridTransport S b Q j p δ) k r) atTop
      (𝓝 (gridFirstMoment S b Q p r)) := by
  obtain ⟨h,hh,rfl⟩ := (rationalGrid_mem Q r).1 hr
  unfold localCellMoment gridFirstMoment gridProfile gridTransport gridSource
  rw [gridRootIndex_center Q h hQ]
  exact rationalCellTransport_moment_tendsto S b Q h j hQ hm p δ hp hδ hδ2 hsmall

theorem gridTransport_tail_tendsto (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (hQ : 0<Q)
    (hm : ∀ m∈S,0<m) (p δ : ℝ) (hp : 2<p) (hδ : 0<δ) (hδ2 : δ≤1/2)
    (hsmall : ∀ m∈S,(m:ℝ)*δ≤1/(2*(Q:ℝ))) (r : ℝ) (hr : r∈rationalGrid Q) (e : ℝ) (he : 0<e) :
    Tendsto (fun k=>localCellTail (gridTransport S b Q j p δ) k r e) atTop (𝓝 0) := by
  obtain ⟨h,hh,rfl⟩ := (rationalGrid_mem Q r).1 hr
  unfold localCellTail gridTransport gridSource
  exact rationalCellTransport_tail_tendsto S b Q h j hQ hm p δ e hp hδ hδ2 hsmall he

theorem gridSource_integrable_test (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (hm : ∀ m∈S,0<m)
    (p δ : ℝ) (hp : 0<p) (hδ : 0≤δ) (k : ℕ) (r : ℝ)
    (ψ : ℝ→ℝ) (hc : Continuous ψ) (G : ℝ) (hb : ∀ x, |ψ x|≤G) :
    Integrable ψ (gridSource S b Q j p δ k r) := by
  let _ := finiteModeCellMeasure_finite S b (Q*k+j) hm p r δ hp hδ
  unfold gridSource
  apply (integrable_const G).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun x=>by rw [Real.norm_eq_abs]; exact hb x

theorem gridCellDiscrepancy_eq (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (hm : ∀ m∈S,0<m)
    (p δ : ℝ) (hp : 2<p) (hδ : 0≤δ) (k : ℕ) (hk : 2≤Q*k+j)
    (ψ : ℝ→ℝ) (hc : Continuous ψ) (G : ℝ) (hb : ∀ x, |ψ x|≤G) :
    cellDiscrepancy (rationalGrid Q) (gridTransport S b Q j p δ) (gridSignedMass S b Q j p δ) k ψ =
      ((Q*k+j:ℕ):ℝ)*(((Q*k+j:ℕ):ℝ)*(∑ r∈rationalGrid Q,
        ∫ x in r-δ..r+δ,ψ x* |finiteModeTail S b (Q*k+j) x|^p)-
        ∑ r∈rationalGrid Q,gridAtomMass S b Q p r*ψ r) := by
  have he (r : ℝ) :
      gridSignedMass S b Q j p δ k r*ψ r+localCellTransport (gridTransport S b Q j p δ) k r ψ =
        ((Q*k+j:ℕ):ℝ)*((∫ x,ψ x ∂gridSource S b Q j p δ k r)-gridAtomMass S b Q p r*ψ r) := by
    let ν : ℕ→ℝ→Measure ℝ := fun _ r=>gridSource S b Q j p δ k r
    have hFin : IsFiniteMeasure (ν (Q*k+j) r) := finiteModeCellMeasure_finite S b (Q*k+j) hm p r δ (by linarith) hδ
    let _ := hFin
    exact scaledCell_identity ν (gridAtomMass S b Q p) (Q*k+j) r ψ
      (gridSource_integrable_test S b Q j hm p δ (by linarith) hδ k r ψ hc G hb)
  have hInt (r : ℝ) : (∫ x,ψ x ∂gridSource S b Q j p δ k r)=
      ((Q*k+j:ℕ):ℝ)*(∫ x in r-δ..r+δ,ψ x* |finiteModeTail S b (Q*k+j) x|^p) :=
    finiteModeCellMeasure_integral S b _ hk hm p r δ (by linarith) hδ ψ
  unfold cellDiscrepancy
  simp_rw [he,hInt]
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.mul_sum]

/-- Actual full finite-mode periodic BL sharp subsequential constant for
both norm conventions, arbitrary finite signed real coefficients, any
real p>2, common denominator Q divisible by supported frequencies.
The LP coefficients are explicit rational-cell correction integrals. -/
theorem actual_finite_grid_BL_limit (sum : Bool) (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ)
    (hQ : 0<Q) (hm : ∀ m∈S,0<m) (hdiv : ∀ m∈S,m∣Q) (p : ℝ) (hp : 2<p) :
    Tendsto (BLSequenceNorm sum (gridActualDiscrepancy S b Q j p)) atTop
      (𝓝 (LPOptimal sum (rationalGrid Q) (gridMassCorrection S b Q j p)
        (∑ r∈rationalGrid Q,gridFirstMoment S b Q p r))) := by
  let δ := gridRadius S Q
  obtain ⟨hδ,hδ2,hδQ,hsmall⟩ := gridRadius_conditions S Q hQ
  let e (k : ℕ) := (finiteModeCoeffMass S b/δ)^p*((Q*k+j:ℕ):ℝ)^(2-p)
  apply finiteCell_BL_limit_with_remainder sum (rationalGrid Q) (rationalGrid_nonempty Q hQ)
    (rationalGrid_Ico Q hQ) (gridTransport S b Q j p δ) (gridSignedMass S b Q j p δ)
    (gridMassCorrection S b Q j p) (gridFirstMoment S b Q p) _ e
  · intro k r hr
    exact gridTransport_integrable S b Q j hm p δ (by linarith) hδ.le k r
  · exact gridSignedMass_tendsto S b Q j hQ hm p δ hp hδ hδ2 hsmall
  · exact gridTransport_moment_tendsto S b Q j hQ hm p δ hp hδ hδ2 hsmall
  · exact gridTransport_tail_tendsto S b Q j hQ hm p δ hp hδ hδ2 hsmall
  · exact gridRemainder_error_tendsto S b Q j hQ p δ hp
  · filter_upwards [tendsto_atTop.1 (progression_tendsto Q j hQ) 2] with k hk
    intro G L ψ hA
    obtain ⟨⟨_,_,hG1,_,_⟩,hc,hper,hb,hLip⟩ := hA
    rw [gridCellDiscrepancy_eq S b Q j hm p δ hp hδ.le k hk ψ hc G hb]
    unfold gridActualDiscrepancy
    rw [actualGrid_integral_decomposition S b Q _ hQ hk hm p δ hp hδ hδQ ψ hc hper]
    have he : ((Q*k+j:ℕ):ℝ) *
        (((Q*k+j:ℕ):ℝ) *
            ((∑ r∈rationalGrid Q, ∫ x in r-δ..r+δ, ψ x * |finiteModeTail S b (Q*k+j) x| ^ p) +
              ∫ x in gridRemainder Q δ, ψ x * |finiteModeTail S b (Q*k+j) x| ^ p) -
          ∑ r∈rationalGrid Q, gridAtomMass S b Q p r * ψ r) -
      ((Q*k+j:ℕ):ℝ) *
        (((Q*k+j:ℕ):ℝ) * (∑ r∈rationalGrid Q, ∫ x in r-δ..r+δ, ψ x * |finiteModeTail S b (Q*k+j) x| ^ p) -
          ∑ r∈rationalGrid Q, gridAtomMass S b Q p r * ψ r) =
      ((Q*k+j:ℕ):ℝ)^2*(∫ x in gridRemainder Q δ,ψ x* |finiteModeTail S b (Q*k+j) x|^p) := by ring
    rw [he]
    exact actualGrid_remainder_estimate S b Q _ hQ (by omega) hm hdiv p δ hp hδ hδ2 hsmall ψ (fun x=>(hb x).trans hG1)

#print axioms actual_finite_grid_BL_limit
end SineResonance
