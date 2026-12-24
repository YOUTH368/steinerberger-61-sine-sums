/- SPDX-License-Identifier: MIT -/
import FiniteModeCellMeasureTransfer
set_option warningAsError true
noncomputable section
open Set Filter Finset MeasureTheory
open scoped Topology BigOperators ENNReal
namespace SingleModeSuperquadratic
open Stein61 Stein61Rate Stein61Fourier SineSquareTail

/-- A uniform test error gives a uniform error between periodic BL suprema. -/
theorem BLSequenceNorm_perturbation (sum : Bool) (T U : ℕ→(ℝ→ℝ)→ℝ) (n : ℕ) (e : ℝ)
    (hU : BddAbove (BLSequenceValues sum U n))
    (h : ∀ G L ψ, BLAdmissible sum G L ψ→|T n ψ-U n ψ|≤e) :
    |BLSequenceNorm sum T n-BLSequenceNorm sum U n|≤e := by
  have h1 : ∀ z∈BLSequenceValues sum T n,z≤BLSequenceNorm sum U n+e := by
    intro z hz
    obtain ⟨G,L,ψ,hA,rfl⟩ := hz
    have hu : |U n ψ|≤BLSequenceNorm sum U n := le_csSup hU ⟨G,L,ψ,hA,rfl⟩
    have he := h G L ψ hA
    have hh := abs_sub_abs_le_abs_sub (T n ψ) (U n ψ)
    linarith
  have hT : BddAbove (BLSequenceValues sum T n) := ⟨_,fun z hz=>h1 z hz⟩
  have h2 : ∀ z∈BLSequenceValues sum U n,z≤BLSequenceNorm sum T n+e := by
    intro z hz
    obtain ⟨G,L,ψ,hA,rfl⟩ := hz
    have ht : |T n ψ|≤BLSequenceNorm sum T n := le_csSup hT ⟨G,L,ψ,hA,rfl⟩
    have he := h G L ψ hA
    have hh := abs_sub_abs_le_abs_sub (U n ψ) (T n ψ)
    rw [abs_sub_comm] at hh
    linarith
  have hD1 : BLSequenceNorm sum T n≤BLSequenceNorm sum U n+e :=
    csSup_le (actualBLValues_nonempty sum T n) (fun z hz=>h1 z hz)
  have hD2 : BLSequenceNorm sum U n≤BLSequenceNorm sum T n+e :=
    csSup_le (actualBLValues_nonempty sum U n) (fun z hz=>h2 z hz)
  rw [abs_le]
  constructor <;> linarith

theorem BLSequenceNorm_tendsto_of_uniform_error (sum : Bool) (T U : ℕ→(ℝ→ℝ)→ℝ) (C : ℝ)
    (e : ℕ→ℝ) (hU : ∀ᶠ n in atTop, BddAbove (BLSequenceValues sum U n))
    (h : ∀ᶠ n in atTop, ∀ G L ψ, BLAdmissible sum G L ψ→|T n ψ-U n ψ|≤e n)
    (hErr : Tendsto e atTop (𝓝 0)) (hLim : Tendsto (BLSequenceNorm sum U) atTop (𝓝 C)) :
    Tendsto (BLSequenceNorm sum T) atTop (𝓝 C) := by
  have hD : Tendsto (fun n=>BLSequenceNorm sum T n-BLSequenceNorm sum U n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ hErr
    filter_upwards [hU,h] with n hn he
    simpa only [Real.norm_eq_abs] using BLSequenceNorm_perturbation sum T U n (e n) hn he
  have hd := hD.add hLim
  simpa only [sub_add_cancel,zero_add] using hd

theorem finiteCell_BLValues_bounded (sum : Bool) (s : Finset ℝ)
    (μ : ℕ→ℝ→Measure ℝ) (cN : ℕ→ℝ→ℝ) (n : ℕ)
    (hI : ∀ r∈s, Integrable (fun x=>|x-r|) (μ n r)) :
    BddAbove (BLSequenceValues sum (cellDiscrepancy s μ cN) n) := by
  let I := ∑ r∈s,localCellMoment μ n r
  have hLP := LPValues_bdd sum s (cN n) I
  refine ⟨LPOptimal sum s (cN n) I,?_⟩
  intro z hz
  obtain ⟨G,L,ψ,hA,rfl⟩ := hz
  have h1 : rootObjective s (cN n) I ψ L≤LPOptimal sum s (cN n) I :=
    le_csSup hLP ⟨G,L,ψ,admissible_feasible sum s G L ψ hA,rfl⟩
  have hNeg := admissible_neg sum G L ψ hA
  have h2 : rootObjective s (cN n) I (fun x=> -ψ x) L≤LPOptimal sum s (cN n) I :=
    le_csSup hLP ⟨G,L,_,admissible_feasible sum s G L _ hNeg,rfl⟩
  have hh := cellDiscrepancy_upper sum s μ cN n G L ψ hA hI
  have hn := cellDiscrepancy_upper sum s μ cN n G L _ hNeg hI
  rw [cellDiscrepancy_odd] at hn
  rw [abs_le]
  unfold I at h1 h2
  constructor <;> linarith

/-- Finite-cell limit with a genuine non-cell remainder, provided its scaled
test contribution vanishes uniformly. The discrepancy T is already scaled
by n, and μ are already scaled transport measures. -/
theorem finiteCell_BL_limit_with_remainder (sum : Bool) (s : Finset ℝ) (hs : s.Nonempty)
    (hRoots : ∀ r∈s,r∈Ico (0:ℝ) 1)
    (μ : ℕ→ℝ→Measure ℝ) (cN : ℕ→ℝ→ℝ) (c I : ℝ→ℝ)
    (T : ℕ→(ℝ→ℝ)→ℝ) (e : ℕ→ℝ)
    (hI : ∀ n r, r∈s→Integrable (fun x=>|x-r|) (μ n r))
    (hMass : ∀ r∈s,Tendsto (fun n=>cN n r) atTop (𝓝 (c r)))
    (hMoment : ∀ r∈s,Tendsto (fun n=>localCellMoment μ n r) atTop (𝓝 (I r)))
    (hTail : ∀ r∈s,∀ δ>0,Tendsto (fun n=>localCellTail μ n r δ) atTop (𝓝 0))
    (hErr : Tendsto e atTop (𝓝 0))
    (hApprox : ∀ᶠ n in atTop, ∀ G L ψ, BLAdmissible sum G L ψ→|T n ψ-cellDiscrepancy s μ cN n ψ|≤e n) :
    Tendsto (BLSequenceNorm sum T) atTop (𝓝 (LPOptimal sum s c (∑ r∈s,I r))) := by
  apply BLSequenceNorm_tendsto_of_uniform_error sum T (cellDiscrepancy s μ cN) _ e
  · exact Eventually.of_forall fun n=>finiteCell_BLValues_bounded sum s μ cN n (hI n)
  · exact hApprox
  · exact hErr
  · exact finiteCell_BL_limit sum s hs hRoots μ cN c I hI hMass hMoment hTail

/-- The standard scaled cell measures and signed mass corrections of a
positive finite-source measure versus an atomic mass at each root. -/
def scaleCellMeasure (ν : ℕ→ℝ→Measure ℝ) (n : ℕ) (r : ℝ) : Measure ℝ := (n:ℝ≥0∞) • ν n r
def signedCellMass (ν : ℕ→ℝ→Measure ℝ) (a : ℝ→ℝ) (n : ℕ) (r : ℝ) : ℝ :=
    (n:ℝ)*((ν n r).real univ-a r)

theorem scaledCell_identity (ν : ℕ→ℝ→Measure ℝ) (a : ℝ→ℝ) (n : ℕ) (r : ℝ) (ψ : ℝ→ℝ)
    [IsFiniteMeasure (ν n r)] (hψ : Integrable ψ (ν n r)) :
    signedCellMass ν a n r*ψ r+localCellTransport (scaleCellMeasure ν) n r ψ =
      (n:ℝ)*((∫ x,ψ x ∂ν n r)-a r*ψ r) := by
  unfold signedCellMass localCellTransport scaleCellMeasure
  rw [integral_smul_measure,ENNReal.toReal_natCast,smul_eq_mul,
    integral_sub hψ (integrable_const _),integral_const,smul_eq_mul]
  ring

theorem scaledCell_sum_identity (s : Finset ℝ) (ν : ℕ→ℝ→Measure ℝ) (a : ℝ→ℝ)
    (n : ℕ) (ψ : ℝ→ℝ) (hFinite : ∀ r∈s,IsFiniteMeasure (ν n r))
    (hψ : ∀ r∈s,Integrable ψ (ν n r)) :
    cellDiscrepancy s (scaleCellMeasure ν) (signedCellMass ν a) n ψ =
      (n:ℝ)*((∑ r∈s,∫ x,ψ x ∂ν n r)-(∑ r∈s,a r*ψ r)) := by
  unfold cellDiscrepancy
  rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  let _ := hFinite r hr
  exact scaledCell_identity ν a n r ψ (hψ r hr)

#print axioms finiteCell_BL_limit_with_remainder
#print axioms scaledCell_sum_identity
end SingleModeSuperquadratic
