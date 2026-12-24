/- SPDX-License-Identifier: MIT -/
import ActualQuarticGridMaxGap
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology Interval
namespace SineResonance
open SingleModeSuperquadratic

/-- The original finite Fourier-mode raw mass discrepancy tested against ψ,
with n-scaled density and additional n factor for its optimal BL rate. -/
def finiteQuarticRawDiscrepancy (S : Finset ℕ) (b : ℕ→ℝ) (Q n : ℕ) (ψ : ℝ→ℝ) : ℝ :=
    (n:ℝ)*((n:ℝ)*(∫ x in (0:ℝ)..1,ψ x* |finiteModeTail S b n x|^(4:ℝ))-
      ∑ r∈rationalGrid Q,gridAtomMass S b Q 4 r*ψ r)

def finiteQuarticRawMaxBL (S : Finset ℕ) (b : ℕ→ℝ) (Q n : ℕ) : ℝ :=
    BLSequenceNorm false (finiteQuarticRawDiscrepancy S b Q) n

theorem finiteQuarticRawMaxBL_progression_eq (S : Finset ℕ) (b : ℕ→ℝ) (Q j k : ℕ) :
    finiteQuarticRawMaxBL S b Q (Q*k+j) =
      BLSequenceNorm false (gridActualDiscrepancy S b Q j 4) k := by
  rfl

/-- Actual subsequential raw maximum-budget nD limit formula at every residue,
with a common denominator grid. -/
theorem actual_finite_quartic_maxBL_progression_limit (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ)
    (hQ : 0<Q) (hS : ∀m∈S,0<m) (hdiv : ∀m∈S,m∣Q) :
    Tendsto (fun k=>finiteQuarticRawMaxBL S b Q (Q*k+j)) atTop
      (𝓝 (LPOptimal false (rationalGrid Q) (gridMassCorrection S b Q j 4)
        (∑ r∈rationalGrid Q,gridFirstMoment S b Q 4 r))) := by
  simp_rw [finiteQuarticRawMaxBL_progression_eq]
  exact actual_finite_grid_BL_limit false S b Q j hQ hS hdiv 4 (by norm_num)

/-- Actual finite p=4 raw max-budget sharp-rate coefficient does not converge,
for any finite nonnegative coefficient set containing positive modes 1 and 2.
Here d is any positive integer such that 2d is a common frequency multiple.
This is a genuine sequence of finite Fourier-mode integrals and atomic BL
norms; the original infinite-series extension is not asserted. -/
theorem actual_finite_quartic_maxBL_no_limit (S : Finset ℕ) (b : ℕ→ℝ) (d : ℕ) (hd : 0<d)
    (hS : ∀m∈S,0<m) (hdiv : ∀m∈S,m∣2*d) (hb : ∀m∈S,0≤b m)
    (h₁ : 1∈S) (h₂ : 2∈S) (hb₁ : 0<b 1) (hb₂ : 0<b 2) :
    ¬∃ L : ℝ,Tendsto (finiteQuarticRawMaxBL S b (2*d)) atTop (𝓝 L) := by
  have hQ : 0<2*d := by omega
  rintro ⟨L,hL⟩
  have h₀ := actual_finite_quartic_maxBL_progression_limit S b (2*d) 0 hQ hS hdiv
  have h₁' := actual_finite_quartic_maxBL_progression_limit S b (2*d) (2*d-1) hQ hS hdiv
  have hL₀ := hL.comp (progression_tendsto (2*d) 0 hQ)
  have hL₁ := hL.comp (progression_tendsto (2*d) (2*d-1) hQ)
  have he₀ := tendsto_nhds_unique h₀ hL₀
  have he₁ := tendsto_nhds_unique h₁' hL₁
  have hgap := actual_quartic_grid_max_LP_gap S b d hd hS hb h₁ h₂ hb₁ hb₂
  rw [he₀,he₁] at hgap
  exact (lt_irrefl _ hgap)

/-- Minimal concrete two-mode example: every pair of positive weights on
frequencies 1 and 2 has genuine different even/odd raw BL constants. -/
theorem actual_two_mode_quartic_maxBL_no_limit (b : ℕ→ℝ) (hb₁ : 0<b 1) (hb₂ : 0<b 2) :
    ¬∃ L : ℝ,Tendsto (finiteQuarticRawMaxBL {1,2} b 2) atTop (𝓝 L) := by
  apply actual_finite_quartic_maxBL_no_limit {1,2} b 1 (by norm_num)
    (fun m hm=>by simp at hm; rcases hm with hm|hm <;> omega)
    (fun m hm=>by simp at hm; rcases hm with rfl|rfl <;> norm_num)
    (fun m hm=>by simp at hm; rcases hm with rfl|rfl; exact hb₁.le; exact hb₂.le)
    (by simp) (by simp) hb₁ hb₂

#print axioms actual_finite_quartic_maxBL_progression_limit
#print axioms actual_finite_quartic_maxBL_no_limit
#print axioms actual_two_mode_quartic_maxBL_no_limit
end SineResonance
