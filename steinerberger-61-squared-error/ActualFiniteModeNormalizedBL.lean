/- SPDX-License-Identifier: MIT -/
import ActualFiniteModeGlobalBL
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology BigOperators Interval ENNReal
namespace SineResonance
open SineSquareTail Stein61Rate Stein61 Stein61Fourier SingleModeSuperquadratic

def gridTotalAtomMass (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ) (p : ℝ) : ℝ :=
  ∑ r∈rationalGrid Q,gridAtomMass S b Q p r
def gridTotalSourceMass (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ((Q*k+j:ℕ):ℝ)*(∫ x in (0:ℝ)..1,|finiteModeTail S b (Q*k+j) x|^p)
def gridTotalCorrection (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ((Q*k+j:ℕ):ℝ)*(gridTotalSourceMass S b Q j p k-gridTotalAtomMass S b Q p)

theorem gridActualDiscrepancy_error (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ)
    (hQ : 0<Q) (hm : ∀ m∈S,0<m) (hdiv : ∀ m∈S,m∣Q) (p : ℝ) (hp : 2<p)
    (δ : ℝ) (hδ : 0<δ) (hδ2 : δ≤1/2) (hδQ : 2*δ<1/(Q:ℝ))
    (hsmall : ∀ m∈S,(m:ℝ)*δ≤1/(2*(Q:ℝ)))
    (k : ℕ) (hk : 2≤Q*k+j) (ψ : ℝ→ℝ) (hc : Continuous ψ) (hper : Function.Periodic ψ 1)
    (hb : ∀ x,|ψ x|≤1) :
    |gridActualDiscrepancy S b Q j p k ψ-
        cellDiscrepancy (rationalGrid Q) (gridTransport S b Q j p δ) (gridSignedMass S b Q j p δ) k ψ|≤
      (finiteModeCoeffMass S b/δ)^p*((Q*k+j:ℕ):ℝ)^(2-p) := by
  rw [gridCellDiscrepancy_eq S b Q j hm p δ hp hδ.le k hk ψ hc 1 hb]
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
  exact actualGrid_remainder_estimate S b Q _ hQ (by omega) hm hdiv p δ hp hδ hδ2 hsmall ψ hb

theorem gridTotalCorrection_tendsto (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ)
    (hQ : 0<Q) (hm : ∀ m∈S,0<m) (hdiv : ∀ m∈S,m∣Q) (p : ℝ) (hp : 2<p) :
    Tendsto (gridTotalCorrection S b Q j p) atTop (𝓝 (∑ r∈rationalGrid Q,gridMassCorrection S b Q j p r)) := by
  let δ := gridRadius S Q
  obtain ⟨hδ,hδ2,hδQ,hsmall⟩ := gridRadius_conditions S Q hQ
  let e (k : ℕ) := (finiteModeCoeffMass S b/δ)^p*((Q*k+j:ℕ):ℝ)^(2-p)
  let c (k : ℕ) := ∑ r∈rationalGrid Q,gridSignedMass S b Q j p δ k r
  have hErr := gridRemainder_error_tendsto S b Q j hQ p δ hp
  have hC : Tendsto c atTop (𝓝 (∑ r∈rationalGrid Q,gridMassCorrection S b Q j p r)) :=
    tendsto_finsetSum _ (gridSignedMass_tendsto S b Q j hQ hm p δ hp hδ hδ2 hsmall)
  have hh : Tendsto (fun k=>gridTotalCorrection S b Q j p k-c k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g:=e) (Eventually.of_forall fun _=>norm_nonneg _) _ hErr
    filter_upwards [tendsto_atTop.1 (progression_tendsto Q j hQ) 2] with k hk
    have h := gridActualDiscrepancy_error S b Q j hQ hm hdiv p hp δ hδ hδ2 hδQ hsmall k hk (fun _=>1)
      continuous_const (fun _=>rfl) (by intro;norm_num)
    simpa [gridActualDiscrepancy,cellDiscrepancy,localCellTransport,gridTotalCorrection,gridTotalSourceMass,gridTotalAtomMass,c,e,Real.norm_eq_abs] using h
  have h := hh.add hC
  simpa only [sub_add_cancel,zero_add] using h

theorem gridTotalSourceMass_tendsto (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ)
    (hQ : 0<Q) (hm : ∀ m∈S,0<m) (hdiv : ∀ m∈S,m∣Q) (p : ℝ) (hp : 2<p) :
    Tendsto (gridTotalSourceMass S b Q j p) atTop (𝓝 (gridTotalAtomMass S b Q p)) := by
  have h := (gridTotalCorrection_tendsto S b Q j hQ hm hdiv p hp).div_atTop
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (progression_tendsto Q j hQ))
  have h' : Tendsto (fun k=>gridTotalSourceMass S b Q j p k-gridTotalAtomMass S b Q p) atTop (𝓝 0) := by
    apply h.congr'
    filter_upwards [tendsto_atTop.1 (progression_tendsto Q j hQ) 1] with k hk
    unfold gridTotalCorrection
    exact mul_div_cancel_left₀ _ (by exact_mod_cast (show Q*k+j≠0 by omega))
  simpa only [sub_add_cancel,zero_add] using h'.add_const (gridTotalAtomMass S b Q p)

def gridNormalizedDiscrepancy (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (p : ℝ) (k : ℕ) (ψ : ℝ→ℝ) : ℝ :=
  ((Q*k+j:ℕ):ℝ)*(((Q*k+j:ℕ):ℝ)*(∫ x in (0:ℝ)..1,ψ x* |finiteModeTail S b (Q*k+j) x|^p)/
    gridTotalSourceMass S b Q j p k-(∑ r∈rationalGrid Q,gridAtomMass S b Q p r*ψ r)/gridTotalAtomMass S b Q p)

def gridNormalizedTransport (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (p δ : ℝ) (k : ℕ) (r : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/gridTotalSourceMass S b Q j p k) • gridTransport S b Q j p δ k r
def gridNormalizedSignedMass (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (p δ : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  (gridSignedMass S b Q j p δ k r-gridAtomMass S b Q p r*gridTotalCorrection S b Q j p k/gridTotalAtomMass S b Q p)/
    gridTotalSourceMass S b Q j p k
def gridNormalizedMassCorrection (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (p r : ℝ) : ℝ :=
  (gridMassCorrection S b Q j p r-gridAtomMass S b Q p r*(∑ t∈rationalGrid Q,gridMassCorrection S b Q j p t)/gridTotalAtomMass S b Q p)/
    gridTotalAtomMass S b Q p
def gridNormalizedFirstMoment (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ) (p r : ℝ) : ℝ :=
  gridFirstMoment S b Q p r/gridTotalAtomMass S b Q p

theorem gridNormalizedSignedMass_tendsto (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (hQ : 0<Q)
    (hm : ∀ m∈S,0<m) (hdiv : ∀ m∈S,m∣Q) (p δ : ℝ) (hp : 2<p) (hδ : 0<δ) (hδ2 : δ≤1/2)
    (hsmall : ∀ m∈S,(m:ℝ)*δ≤1/(2*(Q:ℝ))) (hC : 0<gridTotalAtomMass S b Q p) (r : ℝ) (hr : r∈rationalGrid Q) :
    Tendsto (fun k=>gridNormalizedSignedMass S b Q j p δ k r) atTop
      (𝓝 (gridNormalizedMassCorrection S b Q j p r)) := by
  unfold gridNormalizedSignedMass gridNormalizedMassCorrection
  exact ((gridSignedMass_tendsto S b Q j hQ hm p δ hp hδ hδ2 hsmall r hr).sub
    (((gridTotalCorrection_tendsto S b Q j hQ hm hdiv p hp).const_mul (gridAtomMass S b Q p r)).div_const _)).div
    (gridTotalSourceMass_tendsto S b Q j hQ hm hdiv p hp) hC.ne'

theorem gridNormalizedTransport_moment_tendsto (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (hQ : 0<Q)
    (hm : ∀ m∈S,0<m) (hdiv : ∀ m∈S,m∣Q) (p δ : ℝ) (hp : 2<p) (hδ : 0<δ) (hδ2 : δ≤1/2)
    (hsmall : ∀ m∈S,(m:ℝ)*δ≤1/(2*(Q:ℝ))) (hC : 0<gridTotalAtomMass S b Q p) (r : ℝ) (hr : r∈rationalGrid Q) :
    Tendsto (fun k=>localCellMoment (gridNormalizedTransport S b Q j p δ) k r) atTop
      (𝓝 (gridNormalizedFirstMoment S b Q p r)) := by
  have hM := gridTotalSourceMass_tendsto S b Q j hQ hm hdiv p hp
  unfold gridNormalizedFirstMoment
  apply ((gridTransport_moment_tendsto S b Q j hQ hm p δ hp hδ hδ2 hsmall r hr).div hM hC.ne').congr'
  filter_upwards [(tendsto_order.1 hM).1 0 hC] with k hk
  unfold localCellMoment gridNormalizedTransport
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  simp only [Pi.div_apply]
  ring

theorem gridNormalizedTransport_tail_tendsto (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (hQ : 0<Q)
    (hm : ∀ m∈S,0<m) (hdiv : ∀ m∈S,m∣Q) (p δ : ℝ) (hp : 2<p) (hδ : 0<δ) (hδ2 : δ≤1/2)
    (hsmall : ∀ m∈S,(m:ℝ)*δ≤1/(2*(Q:ℝ))) (hC : 0<gridTotalAtomMass S b Q p) (r : ℝ) (hr : r∈rationalGrid Q) (e : ℝ) (he : 0<e) :
    Tendsto (fun k=>localCellTail (gridNormalizedTransport S b Q j p δ) k r e) atTop (𝓝 0) := by
  have hM := gridTotalSourceMass_tendsto S b Q j hQ hm hdiv p hp
  have h := (gridTransport_tail_tendsto S b Q j hQ hm p δ hp hδ hδ2 hsmall r hr e he).div hM hC.ne'
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [(tendsto_order.1 hM).1 0 hC] with k hk
  unfold localCellTail gridNormalizedTransport
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  simp only [Pi.div_apply]
  ring

theorem gridNormalized_cell_eq (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (p δ : ℝ) (k : ℕ) (ψ : ℝ→ℝ)
    (hM : 0<gridTotalSourceMass S b Q j p k) :
    cellDiscrepancy (rationalGrid Q) (gridNormalizedTransport S b Q j p δ) (gridNormalizedSignedMass S b Q j p δ) k ψ =
      (cellDiscrepancy (rationalGrid Q) (gridTransport S b Q j p δ) (gridSignedMass S b Q j p δ) k ψ-
        gridTotalCorrection S b Q j p k*(∑ r∈rationalGrid Q,gridAtomMass S b Q p r*ψ r)/gridTotalAtomMass S b Q p)/
        gridTotalSourceMass S b Q j p k := by
  unfold cellDiscrepancy gridNormalizedSignedMass localCellTransport gridNormalizedTransport
  simp_rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity : 0≤1/gridTotalSourceMass S b Q j p k),smul_eq_mul]
  have he (r : ℝ) :
      ((gridSignedMass S b Q j p δ k r-gridAtomMass S b Q p r*gridTotalCorrection S b Q j p k/gridTotalAtomMass S b Q p)/gridTotalSourceMass S b Q j p k)*ψ r+
        (1/gridTotalSourceMass S b Q j p k)*(∫ x,ψ x-ψ r ∂gridTransport S b Q j p δ k r)=
      ((gridSignedMass S b Q j p δ k r*ψ r+(∫ x,ψ x-ψ r ∂gridTransport S b Q j p δ k r))-
        gridTotalCorrection S b Q j p k*(gridAtomMass S b Q p r*ψ r)/gridTotalAtomMass S b Q p)/
        gridTotalSourceMass S b Q j p k := by ring
  simp_rw [he]
  rw [←Finset.sum_div,Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum]

theorem gridNormalized_actual_eq (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (p : ℝ) (k : ℕ) (ψ : ℝ→ℝ)
    (hC : 0<gridTotalAtomMass S b Q p) (hM : 0<gridTotalSourceMass S b Q j p k) :
    gridNormalizedDiscrepancy S b Q j p k ψ=
      (gridActualDiscrepancy S b Q j p k ψ-gridTotalCorrection S b Q j p k*
        (∑ r∈rationalGrid Q,gridAtomMass S b Q p r*ψ r)/gridTotalAtomMass S b Q p)/
        gridTotalSourceMass S b Q j p k := by
  unfold gridNormalizedDiscrepancy gridActualDiscrepancy gridTotalCorrection
  field_simp
  ring

/-- Actual normalized finite multitone subsequential sharp BL constant,
under the natural positive target mass condition. Zero mass case is
excluded because normalization is undefined. -/
theorem actual_finite_grid_normalized_BL_limit (sum : Bool) (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ)
    (hQ : 0<Q) (hm : ∀ m∈S,0<m) (hdiv : ∀ m∈S,m∣Q) (p : ℝ) (hp : 2<p)
    (hC : 0<gridTotalAtomMass S b Q p) :
    Tendsto (BLSequenceNorm sum (gridNormalizedDiscrepancy S b Q j p)) atTop
      (𝓝 (LPOptimal sum (rationalGrid Q) (gridNormalizedMassCorrection S b Q j p)
        (∑ r∈rationalGrid Q,gridNormalizedFirstMoment S b Q p r))) := by
  let δ := gridRadius S Q
  obtain ⟨hδ,hδ2,hδQ,hsmall⟩ := gridRadius_conditions S Q hQ
  let e (k : ℕ) := (finiteModeCoeffMass S b/δ)^p*((Q*k+j:ℕ):ℝ)^(2-p)/gridTotalSourceMass S b Q j p k
  have hM := gridTotalSourceMass_tendsto S b Q j hQ hm hdiv p hp
  apply finiteCell_BL_limit_with_remainder sum (rationalGrid Q) (rationalGrid_nonempty Q hQ)
    (rationalGrid_Ico Q hQ) (gridNormalizedTransport S b Q j p δ) (gridNormalizedSignedMass S b Q j p δ)
    (gridNormalizedMassCorrection S b Q j p) (gridNormalizedFirstMoment S b Q p) _ e
  · intro k r hr
    unfold gridNormalizedTransport
    exact (gridTransport_integrable S b Q j hm p δ (by linarith) hδ.le k r).smul_measure ENNReal.ofReal_ne_top
  · exact gridNormalizedSignedMass_tendsto S b Q j hQ hm hdiv p δ hp hδ hδ2 hsmall hC
  · exact gridNormalizedTransport_moment_tendsto S b Q j hQ hm hdiv p δ hp hδ hδ2 hsmall hC
  · exact gridNormalizedTransport_tail_tendsto S b Q j hQ hm hdiv p δ hp hδ hδ2 hsmall hC
  · simpa only [zero_div,Pi.div_def,e] using (gridRemainder_error_tendsto S b Q j hQ p δ hp).div hM hC.ne'
  · filter_upwards [tendsto_atTop.1 (progression_tendsto Q j hQ) 2,(tendsto_order.1 hM).1 0 hC] with k hk hMk
    intro G L ψ hA
    obtain ⟨⟨_,_,hG1,_,_⟩,hc,hper,hb,hLip⟩ := hA
    rw [gridNormalized_actual_eq S b Q j p k ψ hC hMk,gridNormalized_cell_eq S b Q j p δ k ψ hMk,
      ←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hMk]
    exact div_le_div_of_nonneg_right (gridActualDiscrepancy_error S b Q j hQ hm hdiv p hp δ hδ hδ2 hδQ hsmall k hk ψ hc hper (fun x=>(hb x).trans hG1)) hMk.le

#print axioms actual_finite_grid_normalized_BL_limit
end SineResonance
