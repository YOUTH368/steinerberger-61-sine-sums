/- SPDX-License-Identifier: MIT -/
import ActualFiniteModeAtomPositivity
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology BigOperators Interval ENNReal
namespace SineResonance
open SineSquareTail Stein61Rate Stein61 Stein61Fourier SingleModeSuperquadratic

/-- Actual finite source measure on one period; no density surrogate. -/
def finiteModeGlobalMeasure (S : Finset ℕ) (b : ℕ→ℝ) (n : ℕ) (p : ℝ) : Measure ℝ :=
    if 2≤n then (volume.restrict (Ioc (0:ℝ) 1)).withDensity
      (fun x=>ENNReal.ofReal (finiteModeCellDensity S b n p x)) else 0
/-- Actual root-grid atomic measure with explicitly integrated local profiles. -/
def finiteModeGlobalAtomMeasure (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ) (p : ℝ) : Measure ℝ :=
    ∑ r∈rationalGrid Q, ENNReal.ofReal (gridAtomMass S b Q p r) • Measure.dirac r
def finiteModeGlobalProbability (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (p : ℝ) (k : ℕ) : Measure ℝ :=
    ENNReal.ofReal (1/gridTotalSourceMass S b Q j p k) • finiteModeGlobalMeasure S b (Q*k+j) p
def finiteModeGlobalAtomProbability (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ) (p : ℝ) : Measure ℝ :=
    ENNReal.ofReal (1/gridTotalAtomMass S b Q p) • finiteModeGlobalAtomMeasure S b Q p

theorem finiteModeGlobalDensity_integrable (S : Finset ℕ) (b : ℕ→ℝ) (n : ℕ) (hn : 2≤n)
    (hm : ∀ m∈S,0<m) (p : ℝ) (hp : 0<p) :
    Integrable (finiteModeCellDensity S b n p) (volume.restrict (Ioc (0:ℝ) 1)) := by
  exact (finiteModeCellDensity_integrable S b n hn hm p (1/2) (1/2) hp (by norm_num)).mono_measure
    (Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans (by norm_num : Icc (0:ℝ) 1⊆Icc (1/2-1/2) (1/2+1/2))) le_rfl)

theorem finiteModeGlobalMeasure_integral (S : Finset ℕ) (b : ℕ→ℝ) (n : ℕ) (hn : 2≤n)
    (hm : ∀ m∈S,0<m) (p : ℝ) (hp : 0<p) (ψ : ℝ→ℝ) :
    (∫ x,ψ x ∂finiteModeGlobalMeasure S b n p)=
      (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x* |finiteModeTail S b n x|^p) := by
  have hf := finiteModeGlobalDensity_integrable S b n hn hm p hp
  unfold finiteModeGlobalMeasure
  rw [if_pos hn,integral_withDensity_eq_integral_toReal_smul₀ hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top) ψ]
  simp_rw [ENNReal.toReal_ofReal (finiteModeCellDensity_nonneg S b n p _),smul_eq_mul]
  have he (x : ℝ) : finiteModeCellDensity S b n p x*ψ x=(n:ℝ)*(ψ x* |finiteModeTail S b n x|^p) := by unfold finiteModeCellDensity; ring
  simp_rw [he]
  rw [integral_const_mul,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]

theorem finiteModeGlobalAtomMeasure_integral (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ) (p : ℝ) (ψ : ℝ→ℝ) :
    (∫ x,ψ x ∂finiteModeGlobalAtomMeasure S b Q p)=
      ∑ r∈rationalGrid Q,gridAtomMass S b Q p r*ψ r := by
  unfold finiteModeGlobalAtomMeasure
  rw [integral_finsetSum_measure (fun r _=>(integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  have h (r : ℝ) : 0≤gridAtomMass S b Q p r := integral_nonneg fun _=>Real.rpow_nonneg (abs_nonneg _) _
  simp_rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (h _),smul_eq_mul]

theorem finiteModeGlobalMeasure_univ (S : Finset ℕ) (b : ℕ→ℝ) (n : ℕ) (hn : 2≤n)
    (hm : ∀ m∈S,0<m) (p : ℝ) (hp : 0<p) :
    finiteModeGlobalMeasure S b n p univ=ENNReal.ofReal ((n:ℝ)*(∫ x in (0:ℝ)..1,|finiteModeTail S b n x|^p)) := by
  have hf := finiteModeGlobalDensity_integrable S b n hn hm p hp
  unfold finiteModeGlobalMeasure
  rw [if_pos hn,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall (finiteModeCellDensity_nonneg S b n p))]
  unfold finiteModeCellDensity
  rw [integral_const_mul,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]

theorem finiteModeGlobalAtomMeasure_univ (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ) (p : ℝ) :
    finiteModeGlobalAtomMeasure S b Q p univ=ENNReal.ofReal (gridTotalAtomMass S b Q p) := by
  unfold finiteModeGlobalAtomMeasure gridTotalAtomMass
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  exact (ENNReal.ofReal_sum_of_nonneg (fun _ _=>integral_nonneg fun _=>Real.rpow_nonneg (abs_nonneg _) _)).symm

theorem finiteModeGlobalMeasure_finite (S : Finset ℕ) (b : ℕ→ℝ) (n : ℕ)
    (hm : ∀ m∈S,0<m) (p : ℝ) (hp : 0<p) :
    IsFiniteMeasure (finiteModeGlobalMeasure S b n p) := by
  refine ⟨?_⟩
  by_cases hn : 2≤n
  · rw [finiteModeGlobalMeasure_univ S b n hn hm p hp]; exact ENNReal.ofReal_lt_top
  · unfold finiteModeGlobalMeasure
    simp [if_neg hn]

theorem finiteModeGlobalAtomMeasure_finite (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ) (p : ℝ) :
    IsFiniteMeasure (finiteModeGlobalAtomMeasure S b Q p) := by
  refine ⟨?_⟩
  rw [finiteModeGlobalAtomMeasure_univ]
  exact ENNReal.ofReal_lt_top

theorem finiteModeGlobalProbability_isProbability (S : Finset ℕ) (b : ℕ→ℝ) (Q j k : ℕ) (hk : 2≤Q*k+j)
    (hm : ∀ m∈S,0<m) (p : ℝ) (hp : 0<p) (hM : 0<gridTotalSourceMass S b Q j p k) :
    IsProbabilityMeasure (finiteModeGlobalProbability S b Q j p k) := by
  refine ⟨?_⟩
  unfold finiteModeGlobalProbability
  rw [Measure.smul_apply,smul_eq_mul,finiteModeGlobalMeasure_univ S b _ hk hm p hp]
  change ENNReal.ofReal (1/gridTotalSourceMass S b Q j p k)*ENNReal.ofReal (gridTotalSourceMass S b Q j p k)=1
  rw [←ENNReal.ofReal_mul (by positivity : 0≤1/gridTotalSourceMass S b Q j p k),one_div_mul_cancel hM.ne',ENNReal.ofReal_one]

theorem finiteModeGlobalAtomProbability_isProbability (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ) (p : ℝ)
    (hC : 0<gridTotalAtomMass S b Q p) :
    IsProbabilityMeasure (finiteModeGlobalAtomProbability S b Q p) := by
  refine ⟨?_⟩
  unfold finiteModeGlobalAtomProbability
  rw [Measure.smul_apply,smul_eq_mul,finiteModeGlobalAtomMeasure_univ,
    ←ENNReal.ofReal_mul (by positivity : 0≤1/gridTotalAtomMass S b Q p),one_div_mul_cancel hC.ne',ENNReal.ofReal_one]

/-- Genuine global source/atom measure test equality, with n-scaling. -/
theorem finiteModeGlobalMeasure_test_eq (S : Finset ℕ) (b : ℕ→ℝ) (Q j k : ℕ) (hk : 2≤Q*k+j)
    (hm : ∀ m∈S,0<m) (p : ℝ) (hp : 0<p) (ψ : ℝ→ℝ) :
    ((Q*k+j:ℕ):ℝ)*((∫ x,ψ x ∂finiteModeGlobalMeasure S b (Q*k+j) p)-
      (∫ x,ψ x ∂finiteModeGlobalAtomMeasure S b Q p))=gridActualDiscrepancy S b Q j p k ψ := by
  rw [finiteModeGlobalMeasure_integral S b _ hk hm p hp ψ,finiteModeGlobalAtomMeasure_integral]
  rfl

theorem finiteModeGlobalProbability_test_eq (S : Finset ℕ) (b : ℕ→ℝ) (Q j k : ℕ) (hk : 2≤Q*k+j)
    (hm : ∀ m∈S,0<m) (p : ℝ) (hp : 0<p)
    (hM : 0<gridTotalSourceMass S b Q j p k) (hC : 0<gridTotalAtomMass S b Q p) (ψ : ℝ→ℝ) :
    ((Q*k+j:ℕ):ℝ)*((∫ x,ψ x ∂finiteModeGlobalProbability S b Q j p k)-
      (∫ x,ψ x ∂finiteModeGlobalAtomProbability S b Q p))=gridNormalizedDiscrepancy S b Q j p k ψ := by
  unfold finiteModeGlobalProbability finiteModeGlobalAtomProbability gridNormalizedDiscrepancy
  rw [integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity : 0≤1/gridTotalSourceMass S b Q j p k),
    ENNReal.toReal_ofReal (by positivity : 0≤1/gridTotalAtomMass S b Q p),smul_eq_mul,smul_eq_mul,
    finiteModeGlobalMeasure_integral S b _ hk hm p hp ψ,finiteModeGlobalAtomMeasure_integral]
  ring

def periodicMeasureBLValues (sum : Bool) (μ ν : Measure ℝ) : Set ℝ :=
  {z|∃ (G L : ℝ) (ψ : ℝ→ℝ), BLAdmissible sum G L ψ ∧ z=|(∫ x,ψ x ∂μ)-(∫ x,ψ x ∂ν)|}
def periodicMeasureBL (sum : Bool) (μ ν : Measure ℝ) : ℝ :=
  sSup (periodicMeasureBLValues sum μ ν)

theorem periodicMeasureBLValues_nonempty (sum : Bool) (μ ν : Measure ℝ) :
    (periodicMeasureBLValues sum μ ν).Nonempty := by
  exact ⟨_,0,0,fun _=>0,admissible_zero sum,rfl⟩

theorem periodicMeasureBLValues_bdd (sum : Bool) (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    BddAbove (periodicMeasureBLValues sum μ ν) := by
  refine ⟨μ.real univ+ν.real univ,?_⟩
  intro z hz
  obtain ⟨G,L,ψ,⟨⟨_,_,hG1,_,_⟩,_,_,hb,_⟩,rfl⟩ := hz
  have hμ := norm_integral_le_of_norm_le_const (μ:=μ) (f:=ψ) (C:=1) (Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs] using (hb x).trans hG1)
  have hν := norm_integral_le_of_norm_le_const (μ:=ν) (f:=ψ) (C:=1) (Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs] using (hb x).trans hG1)
  rw [Real.norm_eq_abs,one_mul] at hμ hν
  exact (abs_sub _ _).trans (add_le_add hμ hν)

/-- Positive scalar factors commute with the nonempty bounded supremum. -/
theorem sSup_image_pos_mul (s : Set ℝ) (hs : s.Nonempty) (hB : BddAbove s) (a : ℝ) (ha : 0<a) :
    sSup ((fun x=>a*x) '' s)=a*sSup s := by
  have hU : ∀ z∈(fun x=>a*x) '' s,z≤a*sSup s := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact mul_le_mul_of_nonneg_left (le_csSup hB hx) ha.le
  apply le_antisymm (csSup_le (hs.image _) hU)
  have hImage : BddAbove ((fun x=>a*x) '' s) := ⟨_,hU⟩
  have hLe : sSup s≤sSup ((fun x=>a*x) '' s)/a := by
    apply csSup_le hs
    intro z hz
    apply (le_div_iff₀ ha).2
    rw [mul_comm z a]
    exact le_csSup hImage ⟨z,hz,rfl⟩
  simpa only [mul_comm] using (le_div_iff₀ ha).1 hLe

theorem scaled_periodicMeasureBL_eq (sum : Bool) (T : ℕ→(ℝ→ℝ)→ℝ) (k : ℕ)
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (a : ℝ) (ha : 0<a)
    (h : ∀ ψ : ℝ→ℝ, T k ψ=a*((∫ x,ψ x ∂μ)-(∫ x,ψ x ∂ν))) :
    BLSequenceNorm sum T k=a*periodicMeasureBL sum μ ν := by
  have hSet : BLSequenceValues sum T k=(fun z=>a*z) '' periodicMeasureBLValues sum μ ν := by
    ext z
    constructor
    · rintro ⟨G,L,ψ,hA,rfl⟩
      refine ⟨_,⟨G,L,ψ,hA,rfl⟩,?_⟩
      rw [h,abs_mul,abs_of_pos ha]
    · rintro ⟨_,⟨G,L,ψ,hA,rfl⟩,rfl⟩
      refine ⟨G,L,ψ,hA,?_⟩
      rw [h,abs_mul,abs_of_pos ha]
  unfold BLSequenceNorm periodicMeasureBL
  rw [hSet,sSup_image_pos_mul _ (periodicMeasureBLValues_nonempty sum μ ν)
    (periodicMeasureBLValues_bdd sum μ ν) a ha]

/-- Global genuine finite measures, sharp exact subsequential periodic BL
limit for either norm convention. -/
theorem genuine_actual_finite_grid_BL_limit (sum : Bool) (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ)
    (hQ : 0<Q) (hm : ∀ m∈S,0<m) (hdiv : ∀ m∈S,m∣Q) (p : ℝ) (hp : 2<p) :
    Tendsto (fun k=>((Q*k+j:ℕ):ℝ)*periodicMeasureBL sum (finiteModeGlobalMeasure S b (Q*k+j) p)
      (finiteModeGlobalAtomMeasure S b Q p)) atTop
      (𝓝 (LPOptimal sum (rationalGrid Q) (gridMassCorrection S b Q j p)
        (∑ r∈rationalGrid Q,gridFirstMoment S b Q p r))) := by
  apply (actual_finite_grid_BL_limit sum S b Q j hQ hm hdiv p hp).congr'
  filter_upwards [tendsto_atTop.1 (progression_tendsto Q j hQ) 2] with k hk
  let _ := finiteModeGlobalMeasure_finite S b (Q*k+j) hm p (by linarith)
  let _ := finiteModeGlobalAtomMeasure_finite S b Q p
  exact scaled_periodicMeasureBL_eq sum _ k _ _ _ (by positivity)
    (fun ψ=>(finiteModeGlobalMeasure_test_eq S b Q j k hk hm p (by linarith) ψ).symm)

theorem genuine_actual_finite_grid_probabilities_eventually (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ)
    (hQ : 0<Q) (hm : ∀ m∈S,0<m) (hdiv : ∀ m∈S,m∣Q) (p : ℝ) (hp : 2<p)
    (hne : ∃ m∈S,b m≠0) :
    IsProbabilityMeasure (finiteModeGlobalAtomProbability S b Q p) ∧
      ∀ᶠ k : ℕ in atTop, IsProbabilityMeasure (finiteModeGlobalProbability S b Q j p k) := by
  have hC := gridTotalAtomMass_pos_of_nontrivial S b Q hQ hm hdiv p hp hne
  refine ⟨finiteModeGlobalAtomProbability_isProbability S b Q p hC,?_⟩
  filter_upwards [(tendsto_order.1 (gridTotalSourceMass_tendsto S b Q j hQ hm hdiv p hp)).1 0 hC,
    tendsto_atTop.1 (progression_tendsto Q j hQ) 2] with k hM hk
  exact finiteModeGlobalProbability_isProbability S b Q j k hk hm p (by linarith) hM

/-- Global genuine probability measures exact normalized finite-mode
periodic BL LP limit, under nontrivial coefficients. -/
theorem genuine_actual_finite_grid_normalized_BL_limit (sum : Bool) (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ)
    (hQ : 0<Q) (hm : ∀ m∈S,0<m) (hdiv : ∀ m∈S,m∣Q) (p : ℝ) (hp : 2<p)
    (hne : ∃ m∈S,b m≠0) :
    Tendsto (fun k=>((Q*k+j:ℕ):ℝ)*periodicMeasureBL sum (finiteModeGlobalProbability S b Q j p k)
      (finiteModeGlobalAtomProbability S b Q p)) atTop
      (𝓝 (LPOptimal sum (rationalGrid Q) (gridNormalizedMassCorrection S b Q j p)
        (∑ r∈rationalGrid Q,gridNormalizedFirstMoment S b Q p r))) := by
  have hC := gridTotalAtomMass_pos_of_nontrivial S b Q hQ hm hdiv p hp hne
  apply (actual_finite_grid_normalized_BL_limit_nontrivial sum S b Q j hQ hm hdiv p hp hne).congr'
  filter_upwards [(tendsto_order.1 (gridTotalSourceMass_tendsto S b Q j hQ hm hdiv p hp)).1 0 hC,
    tendsto_atTop.1 (progression_tendsto Q j hQ) 2] with k hM hk
  let _ := finiteModeGlobalProbability_isProbability S b Q j k hk hm p (by linarith) hM
  let _ := finiteModeGlobalAtomProbability_isProbability S b Q p hC
  exact scaled_periodicMeasureBL_eq sum _ k _ _ _ (by positivity)
    (fun ψ=>(finiteModeGlobalProbability_test_eq S b Q j k hk hm p (by linarith) hM hC ψ).symm)

#print axioms genuine_actual_finite_grid_BL_limit
#print axioms genuine_actual_finite_grid_normalized_BL_limit
#print axioms genuine_actual_finite_grid_probabilities_eventually
end SineResonance
