/- SPDX-License-Identifier: MIT -/
import FiniteModeBLLimitAssembly
set_option warningAsError true
noncomputable section
open Set Filter Finset MeasureTheory
open scoped Topology BigOperators
namespace SingleModeSuperquadratic
open Stein61 Stein61Rate Stein61Fourier SineSquareTail

/-- Local measures already include the n² transport scaling. The mass
coefficient is supplied independently, allowing signed correction. -/
def localCellMoment (μ : ℕ→ℝ→Measure ℝ) (n : ℕ) (r : ℝ) : ℝ :=
    ∫ x,|x-r| ∂μ n r
def localCellTail (μ : ℕ→ℝ→Measure ℝ) (n : ℕ) (r δ : ℝ) : ℝ :=
    ∫ x,(Metric.ball r δ)ᶜ.indicator (fun y=>|y-r|) x ∂μ n r
def localCellTransport (μ : ℕ→ℝ→Measure ℝ) (n : ℕ) (r : ℝ) (ψ : ℝ→ℝ) : ℝ :=
    ∫ x,ψ x-ψ r ∂μ n r

def cellDiscrepancy (s : Finset ℝ) (μ : ℕ→ℝ→Measure ℝ) (cN : ℕ→ℝ→ℝ) (n : ℕ) (ψ : ℝ→ℝ) : ℝ :=
    ∑ r∈s, (cN n r*ψ r+localCellTransport μ n r ψ)

theorem localCellTransport_integrable (μ : Measure ℝ) (r L : ℝ) (_hL : 0≤L)
    (ψ : ℝ→ℝ) (hc : Continuous ψ) (hLip : ∀ x y, |ψ x-ψ y|≤L*|x-y|)
    (hI : Integrable (fun x=>|x-r|) μ) :
    Integrable (fun x=>ψ x-ψ r) μ := by
  apply (hI.const_mul L).mono'
  · exact (hc.sub continuous_const).aestronglyMeasurable
  · exact Eventually.of_forall fun x=>by rw [Real.norm_eq_abs]; exact hLip x r

theorem localCellTransport_upper (μ : ℕ→ℝ→Measure ℝ) (n : ℕ) (r L : ℝ) (hL : 0≤L)
    (ψ : ℝ→ℝ) (hc : Continuous ψ) (hLip : ∀ x y, |ψ x-ψ y|≤L*|x-y|)
    (hI : Integrable (fun x=>|x-r|) (μ n r)) :
    localCellTransport μ n r ψ≤L*localCellMoment μ n r := by
  unfold localCellTransport localCellMoment
  rw [←integral_const_mul]
  exact integral_mono (localCellTransport_integrable (μ n r) r L hL ψ hc hLip hI) (hI.const_mul L)
    (fun x=>(le_abs_self _).trans (hLip x r))

/-- Exact positive cusp near the root makes the transport term asymptotically
equal to L times the first moment, provided the exterior first moment
vanishes. No total mass control of the local transport measures is needed. -/
theorem localCellTransport_cusp_tendsto (μ : ℕ→ℝ→Measure ℝ) (r L I : ℝ) (hL : 0≤L)
    (ψ : ℝ→ℝ) (hc : Continuous ψ) (hLip : ∀ x y, |ψ x-ψ y|≤L*|x-y|)
    (hNear : ∀ᶠ x in 𝓝 r, ψ x=ψ r+L*|x-r|)
    (hI : ∀ n, Integrable (fun x=>|x-r|) (μ n r))
    (hMoment : Tendsto (fun n=>localCellMoment μ n r) atTop (𝓝 I))
    (hTail : ∀ δ>0, Tendsto (fun n=>localCellTail μ n r δ) atTop (𝓝 0)) :
    Tendsto (fun n=>localCellTransport μ n r ψ) atTop (𝓝 (L*I)) := by
  obtain ⟨δ,hδ,hBall⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  have hE : Tendsto (fun n=>localCellTransport μ n r ψ-L*localCellMoment μ n r) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g:=fun n=>2*L*localCellTail μ n r δ) (Eventually.of_forall (fun _=>norm_nonneg _))
    · apply Eventually.of_forall
      intro n
      have hf := localCellTransport_integrable (μ n r) r L hL ψ hc hLip (hI n)
      have hg := (hI n).const_mul L
      have hD := hf.sub hg
      have hTailI := ((hI n).indicator (show MeasurableSet (Metric.ball r δ)ᶜ from Metric.isOpen_ball.measurableSet.compl)).const_mul (2*L)
      unfold localCellTransport localCellMoment localCellTail
      rw [←integral_const_mul,←integral_const_mul,←integral_sub hf hg]
      refine (norm_integral_le_integral_norm _).trans ?_
      apply integral_mono hD.norm hTailI
      intro x
      change ‖ψ x-ψ r-L*|x-r|‖ ≤ 2*L*(Metric.ball r δ)ᶜ.indicator (fun y=>|y-r|) x
      by_cases hx : x∈Metric.ball r δ
      · rw [indicator_of_notMem (show x∉(Metric.ball r δ)ᶜ from fun h=>h hx),mul_zero,
          hBall x hx]
        simp
      · rw [indicator_of_mem (show x∈(Metric.ball r δ)ᶜ from hx),Real.norm_eq_abs]
        calc
          _ ≤ |ψ x-ψ r|+abs (L * |x-r|) := abs_sub _ _
          _ ≤ _ := by
            rw [abs_of_nonneg (mul_nonneg hL (abs_nonneg _))]
            linarith [hLip x r]
    · simpa using (hTail δ hδ).const_mul (2*L)
  have h := hE.add (hMoment.const_mul L)
  simp only [sub_add_cancel,zero_add] at h
  exact h

theorem cellDiscrepancy_odd (s : Finset ℝ) (μ : ℕ→ℝ→Measure ℝ) (cN : ℕ→ℝ→ℝ)
    (n : ℕ) (ψ : ℝ→ℝ) :
    cellDiscrepancy s μ cN n (fun x=> -ψ x)= -cellDiscrepancy s μ cN n ψ := by
  unfold cellDiscrepancy localCellTransport
  have he (r x : ℝ) : -ψ x-(-ψ r)=-(ψ x-ψ r) := by ring
  simp_rw [he,integral_neg,mul_neg,←neg_add,Finset.sum_neg_distrib]

theorem cellDiscrepancy_upper (sum : Bool) (s : Finset ℝ) (μ : ℕ→ℝ→Measure ℝ) (cN : ℕ→ℝ→ℝ)
    (n : ℕ) (G L : ℝ) (ψ : ℝ→ℝ) (hA : BLAdmissible sum G L ψ)
    (hI : ∀ r∈s, Integrable (fun x=>|x-r|) (μ n r)) :
    cellDiscrepancy s μ cN n ψ≤rootObjective s (cN n) (∑ r∈s,localCellMoment μ n r) ψ L := by
  obtain ⟨⟨_,hL,_,_,_⟩,hc,_,_,hLip⟩ := hA
  unfold cellDiscrepancy rootObjective
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r hr
  exact add_le_add le_rfl (localCellTransport_upper μ n r L hL ψ hc hLip (hI r hr))

/-- Complete conditional finite-cell model result: only convergence of the
signed mass coefficients, local first moments, and vanishing exterior
first moments are assumed. The actual Fourier analysis must establish
these conditions before invoking this theorem. -/
theorem finiteCell_BL_limit (sum : Bool) (s : Finset ℝ) (hs : s.Nonempty)
    (hRoots : ∀ r∈s,r∈Ico (0:ℝ) 1)
    (μ : ℕ→ℝ→Measure ℝ) (cN : ℕ→ℝ→ℝ) (c I : ℝ→ℝ)
    (hI : ∀ n r, r∈s→Integrable (fun x=>|x-r|) (μ n r))
    (hMass : ∀ r∈s,Tendsto (fun n=>cN n r) atTop (𝓝 (c r)))
    (hMoment : ∀ r∈s,Tendsto (fun n=>localCellMoment μ n r) atTop (𝓝 (I r)))
    (hTail : ∀ r∈s,∀ δ>0,Tendsto (fun n=>localCellTail μ n r δ) atTop (𝓝 0)) :
    Tendsto (BLSequenceNorm sum (cellDiscrepancy s μ cN)) atTop
      (𝓝 (LPOptimal sum s c (∑ r∈s,I r))) := by
  let IN (n : ℕ) := ∑ r∈s, localCellMoment μ n r
  let It := ∑ r∈s,I r
  let e (n : ℕ) := (∑ r∈s,|cN n r-c r|)+|IN n-It|
  have hIS : Tendsto IN atTop (𝓝 It) := tendsto_finsetSum s hMoment
  have hSum : Tendsto (fun n=>∑ r∈s,|cN n r-c r|) atTop (𝓝 0) := by
    have h := tendsto_finsetSum s (fun r hr=>(hMass r hr).sub_const (c r) |>.abs)
    simp only [sub_self,abs_zero,Finset.sum_const_zero] at h
    exact h
  have hErr : Tendsto e atTop (𝓝 0) := by
    have h := hSum.add ((hIS.sub_const It).abs)
    simpa [e] using h
  apply finiteMode_BL_limit_of_uniform_and_cusp sum s hs hRoots c It _ e
    (cellDiscrepancy_odd s μ cN) hErr
  · intro n G L ψ hA
    have hU := cellDiscrepancy_upper sum s μ cN n G L ψ hA (hI n)
    exact hU.trans (rootObjective_uniform_error sum s (cN n) c (IN n) It G L ψ (admissible_feasible sum s G L ψ hA))
  · intro G L ψ hA hCusp
    obtain ⟨⟨_,hL,_,_,_⟩,hc,_,_,hLip⟩ := hA
    have hT := tendsto_finsetSum s (fun r hr=>(hMass r hr).mul_const (ψ r) |>.add
      (localCellTransport_cusp_tendsto μ r L (I r) hL ψ hc hLip (hCusp r hr)
        (fun n=>hI n r hr) (hMoment r hr) (hTail r hr)))
    unfold rootObjective
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    exact hT

#print axioms localCellTransport_cusp_tendsto
#print axioms finiteCell_BL_limit
end SingleModeSuperquadratic
