/- SPDX-License-Identifier: MIT -/
import QuarticUniformPrefixTransfer
import MovingRingActualRawSharpBL
import Mathlib.Data.Real.Pointwise
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Pointwise
namespace SineResonance
open SineMovingRing SingleModeSuperquadratic

/-- Raw actual original p=4 test discrepancy, including the additional
factor n of its sharp O(1/n) BL rate. -/
def originalQuarticScaledTest (n : ℕ) (ψ : ℝ→ℝ) : ℝ :=
  (n:ℝ)*(actualFiniteTest n 4 ψ-actualAtomTest 4 ψ)

def originalQuarticScaledBL (n : ℕ) : ℝ :=
  BLSequenceNorm false originalQuarticScaledTest n

theorem originalQuarticScaledTest_eq_measure (n : ℕ) (hn : 2≤n) (ψ : ℝ→ℝ) :
    originalQuarticScaledTest n ψ =
      (n:ℝ)*((∫ x,ψ x ∂actualFinitePowerMeasure n 4)-
        (∫ x,ψ x ∂actualAtomPowerMeasure 4)) := by
  unfold originalQuarticScaledTest
  rw [actualFinitePowerMeasure_integral n hn 4 (by norm_num) ψ,actualAtomPowerMeasure_integral 4 ψ]

theorem originalQuarticScaledBL_eq_measure (n : ℕ) (hn : 2≤n) :
    originalQuarticScaledBL n =
      (n:ℝ)*powerMeasureBLNorm (actualFinitePowerMeasure n 4) (actualAtomPowerMeasure 4) 2 := by
  have hnR : 0≤(n:ℝ) := Nat.cast_nonneg n
  have he :
      BLSequenceValues false originalQuarticScaledTest n =
      (n:ℝ) • powerMeasureBLValues (actualFinitePowerMeasure n 4) (actualAtomPowerMeasure 4) 2 := by
    ext z
    constructor
    · rintro ⟨G,L,ψ,⟨⟨hG,hL,hG1,hL1,_⟩,hc,hper,hb,hLip⟩,rfl⟩
      rw [mem_smul_set]
      refine ⟨_,⟨ψ,G,L,hc.measurable,hper,hG,hL,hG1,hL1,by linarith,hb,hLip,rfl⟩,?_⟩
      rw [originalQuarticScaledTest_eq_measure n hn ψ,abs_mul,abs_of_nonneg hnR,smul_eq_mul]
    · rintro ⟨z,⟨ψ,G,L,hψ,hper,hG,hL,hG1,hL1,_,hb,hLip,rfl⟩,rfl⟩
      have hLip' : LipschitzWith ⟨L,hL⟩ ψ := by
        apply LipschitzWith.of_dist_le_mul
        intro x y
        rw [Real.dist_eq,Real.dist_eq]
        change |ψ x-ψ y|≤L*|x-y|
        exact hLip x y
      refine ⟨G,L,ψ,⟨⟨hG,hL,hG1,hL1,by intro h; contradiction⟩,hLip'.continuous,hper,hb,hLip⟩,?_⟩
      rw [originalQuarticScaledTest_eq_measure n hn ψ,abs_mul,abs_of_nonneg hnR]
      rfl
  unfold originalQuarticScaledBL BLSequenceNorm powerMeasureBLNorm
  rw [he,Real.sSup_smul_of_nonneg hnR,smul_eq_mul]

/-- Uniform comparison of two absolute BL suprema from a uniform tested
error. Boundedness of the second family follows from the first and
the uniform test error, so no attainment or independent bound needed. -/
theorem BLSequenceNorm_approximation (sum : Bool)
    (T U : ℕ→(ℝ→ℝ)→ℝ) (n : ℕ) (ε : ℝ)
    (hT : BddAbove (BLSequenceValues sum T n))
    (h : ∀ G L ψ,BLAdmissible sum G L ψ→|T n ψ-U n ψ|≤ε) :
    |BLSequenceNorm sum T n-BLSequenceNorm sum U n|≤ε := by
  have hTval (G L : ℝ) (ψ : ℝ→ℝ) (hψ : BLAdmissible sum G L ψ) :
      |T n ψ|≤BLSequenceNorm sum T n := le_csSup hT ⟨G,L,ψ,hψ,rfl⟩
  have hUle : ∀ z∈BLSequenceValues sum U n,z≤BLSequenceNorm sum T n+ε := by
    rintro z ⟨G,L,ψ,hψ,rfl⟩
    have h1 := h G L ψ hψ
    have h2 := hTval G L ψ hψ
    calc
      |U n ψ| = |(U n ψ-T n ψ)+T n ψ| := by ring_nf
      _ ≤ |U n ψ-T n ψ|+|T n ψ| := abs_add_le _ _
      _ ≤ _ := by rw [abs_sub_comm (U n ψ)]; linarith
  have hU : BddAbove (BLSequenceValues sum U n) := ⟨_,hUle⟩
  have hupper : BLSequenceNorm sum U n≤BLSequenceNorm sum T n+ε :=
    csSup_le (actualBLValues_nonempty sum U n) hUle
  have hlower : BLSequenceNorm sum T n≤BLSequenceNorm sum U n+ε := by
    apply csSup_le (actualBLValues_nonempty sum T n)
    rintro z ⟨G,L,ψ,hψ,rfl⟩
    have h1 := h G L ψ hψ
    have h2 : |U n ψ|≤BLSequenceNorm sum U n := le_csSup hU ⟨G,L,ψ,hψ,rfl⟩
    calc
      |T n ψ| = |(T n ψ-U n ψ)+U n ψ| := by ring_nf
      _ ≤ |T n ψ-U n ψ|+|U n ψ| := abs_add_le _ _
      _ ≤ _ := by linarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem originalQuarticScaledBL_bdd (n : ℕ) (hn : 2≤n) :
    BddAbove (BLSequenceValues false originalQuarticScaledTest n) := by
  obtain ⟨C,hC,hBound⟩ := actualRawPowerMeasure_upper 4 (by norm_num)
  refine ⟨2*C,?_⟩
  rintro z ⟨G,L,ψ,⟨⟨hG,hL,hG1,hL1,_⟩,hc,hper,hb,hLip⟩,rfl⟩
  have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [originalQuarticScaledTest_eq_measure n hn ψ,abs_mul,abs_of_nonneg hnR.le]
  have h := hBound n hn ψ hc.measurable hper G L hG hL hb hLip
  calc
    _ ≤ (n:ℝ)*(C*(G+L)/(n:ℝ)) := mul_le_mul_of_nonneg_left h hnR.le
    _ = C*(G+L) := by field_simp
    _ ≤ 2*C := by nlinarith

/-- Clean interface for the final actual quartic cutoff theorem. Any uniform
bound on the tested full-vs-prefix discrepancy gives the needed norm bound. -/
theorem originalQuarticScaledBL_cutoff_of_test_bound
    (n : ℕ) (hn : 2≤n) (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ) (ε : ℝ)
    (h : ∀ ψ : ℝ→ℝ,Measurable ψ→Function.Periodic ψ 1→
      (∀ x,|ψ x|≤1)→(∀ x y,|ψ x-ψ y|≤|x-y|) →
      |originalQuarticScaledTest n ψ-finiteQuarticRawDiscrepancy S b Q n ψ|≤ε) :
    |originalQuarticScaledBL n-finiteQuarticRawMaxBL S b Q n|≤ε := by
  apply BLSequenceNorm_approximation false originalQuarticScaledTest (finiteQuarticRawDiscrepancy S b Q) n ε
      (originalQuarticScaledBL_bdd n hn)
  intro G L ψ hψ
  obtain ⟨⟨hG,hL,hG1,hL1,_⟩,hc,hper,hb,hLip⟩ := hψ
  exact h ψ hc.measurable hper (fun x=>(hb x).trans hG1)
    (fun x y=>(hLip x y).trans (mul_le_of_le_one_left (abs_nonneg _) hL1))

/-- Final genuine actual original measure conclusion, conditional only on
the uniform tested prefix approximation and elementary prefix hypotheses.
Use the actual full-vs-prefix uniform cutoff theorem to discharge hcut. -/
theorem originalQuarticRawMaxMeasure_no_limit_of_test_cutoff
    (S : ℕ→Finset ℕ) (b : ℕ→ℝ) (d : ℕ→ℕ) (ε : ℕ→ℝ)
    (hb₁ : 0<b 1) (hb₂ : 0<b 2)
    (hε : Tendsto ε atTop (𝓝 0))
    (hd : ∀ᶠ M in atTop,0<d M)
    (hS : ∀ᶠ M in atTop, ∀ m ∈ S M, 0 < m)
    (hdiv : ∀ᶠ M in atTop, ∀ m ∈ S M, m ∣ 2*d M)
    (hb : ∀ᶠ M in atTop, ∀ m ∈ S M, 0 ≤ b m)
    (h₁ : ∀ᶠ M in atTop,1∈S M) (h₂ : ∀ᶠ M in atTop,2∈S M)
    (hcut : ∀ᶠ M in atTop,∀ᶠ n in atTop,∀ ψ : ℝ→ℝ,
      Measurable ψ→Function.Periodic ψ 1→(∀ x,|ψ x|≤1)→
        (∀ x y,|ψ x-ψ y|≤|x-y|)→
        |originalQuarticScaledTest n ψ-finiteQuarticRawDiscrepancy (S M) b (2*d M) n ψ|≤ε M) :
    ¬∃ L : ℝ,Tendsto (fun n : ℕ=>(n:ℝ)*
      powerMeasureBLNorm (actualFinitePowerMeasure n 4) (actualAtomPowerMeasure 4) 2)
      atTop (𝓝 L) := by
  have hcut' : ∀ᶠ M in atTop,∀ᶠ n in atTop,
      |originalQuarticScaledBL n-finiteQuarticRawMaxBL (S M) b (2*d M) n|≤ε M := by
    filter_upwards [hcut] with M hM
    filter_upwards [hM,eventually_ge_atTop (2:ℕ)] with n hN hn
    exact originalQuarticScaledBL_cutoff_of_test_bound n hn (S M) b (2*d M) (ε M) hN
  have hNo := quartic_actual_no_limit_of_uniform_prefix_cutoff originalQuarticScaledBL S b d ε
    hb₁ hb₂ hε hd hS hdiv hb h₁ h₂ hcut'
  rintro ⟨L,hL⟩
  apply hNo
  refine ⟨L,hL.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  exact (originalQuarticScaledBL_eq_measure n hn).symm

#print axioms originalQuarticScaledBL_eq_measure
#print axioms BLSequenceNorm_approximation
#print axioms originalQuarticRawMaxMeasure_no_limit_of_test_cutoff
end SineResonance
