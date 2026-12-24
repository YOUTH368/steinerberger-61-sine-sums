/- SPDX-License-Identifier: MIT -/
import QuarticProfiniteTransfer
import ActualQuarticFiniteOscillation
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace SineResonance
open SingleModeSuperquadratic Stein61

/-- Cutoff-independent positive residue-gap witness using only modes 1,2. -/
def δ₄ (b : ℕ→ℝ) : ℝ :=
  2*min (2*b 2^4*(∫ y,positiveProfile 2 y^3*modeCos 2 y))
    (2*b 1*b 2^3*(∫ y,positiveProfile 2 y^3*modeCos 1 y))

theorem δ₄_pos (b : ℕ→ℝ) (hb₁ : 0<b 1) (hb₂ : 0<b 2) : 0<δ₄ b := by
  unfold δ₄
  apply mul_pos (by norm_num)
  apply lt_min
  · exact mul_pos (by positivity) (actual_profile_cube_cos_positive 2 (by norm_num) 2)
  · exact mul_pos (by positivity)
      (by simpa [positiveProfile,modeCos] using actual_profile_cube_cos_positive 2 (by norm_num) 1)

/-- Quantifies the finite max-budget LP residue separation by one uniform
constant depending only on the first two positive mode coefficients. -/
theorem actual_quartic_grid_max_LP_gap_quantitative (S : Finset ℕ) (b : ℕ→ℝ) (d : ℕ)
    (hd : 0<d) (hS : ∀m∈S,0<m) (hb : ∀m∈S,0≤b m)
    (h₁ : 1∈S) (h₂ : 2∈S) (hb₁ : 0<b 1) (hb₂ : 0<b 2) :
    δ₄ b ≤
      LPOptimal false (rationalGrid (2*d)) (gridMassCorrection S b (2*d) 0 4)
        (∑ r∈rationalGrid (2*d),gridFirstMoment S b (2*d) 4 r) -
      LPOptimal false (rationalGrid (2*d)) (gridMassCorrection S b (2*d) (2*d-1) 4)
        (∑ r∈rationalGrid (2*d),gridFirstMoment S b (2*d) 4 r) := by
  let s := rationalGrid (2*d)
  let I := ∑ r∈s,gridFirstMoment S b (2*d) 4 r
  let c₀ := gridMassCorrection S b (2*d) 0 4
  let c₁ := gridMassCorrection S b (2*d) (2*d-1) 4
  change δ₄ b≤LPOptimal false s c₀ I-LPOptimal false s c₁ I
  obtain ⟨hg,hgap⟩ := half_grid_gap S b d hd hS hb h₁ h₂ hb₁ hb₂
  have hI : 0≤I := sum_nonneg (fun r hr=>integral_nonneg (fun _=>by positivity))
  have hc (r : ℝ) (hr : r∈s) : c₀ r≤0 := by
    unfold c₀
    rw [gridMassCorrection_quartic,(quarticLocalCorrection_signs S b (2*d) (gridRootIndex (2*d) r) (by omega) hS).1]
    linarith [resonantMass_nonneg S b (2*d) (gridRootIndex (2*d) r),
      nonresCorrection_nonneg S b (2*d) (gridRootIndex (2*d) r) hS hb]
  have hlo := LPOptimal_max_negative s c₀ I hc
  have hhi : LPOptimal false s c₁ I≤(∑ r∈s,|c₁ r|)+I := by
    unfold LPOptimal
    apply csSup_le (LPValues_nonempty _ _ _ _)
    intro x hx
    -- explicit upper bound independent of selected bounding witness
    obtain ⟨G,L,v,⟨⟨hG,hL,hG1,hL1,_⟩,hv,_⟩,rfl⟩ := hx
    unfold rootObjective
    exact add_le_add (sum_le_sum fun r hr=> (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ((hv r hr).trans hG1)))
      (mul_le_of_le_one_left hI hL1)
  change 2*min _ _≤(∑ r∈s,|c₀ r|)-(∑ r∈s,|c₁ r|) at hgap
  unfold δ₄
  linarith

/-- Uniform cutoff suffices to transfer the actual finite p4 max-BL
oscillation to a full sequence F. The caller must prove the actual
approximation bound; no other hypotheses on the full sequence are needed. -/
theorem quartic_actual_no_limit_of_uniform_prefix_cutoff
    (F : ℕ→ℝ) (S : ℕ→Finset ℕ) (b : ℕ→ℝ) (d : ℕ→ℕ) (ε : ℕ→ℝ)
    (hb₁ : 0<b 1) (hb₂ : 0<b 2)
    (hε : Tendsto ε atTop (𝓝 0))
    (hd : ∀ᶠ M in atTop,0<d M)
    (hS : ∀ᶠ M in atTop,∀m∈S M,0<m)
    (hdiv : ∀ᶠ M in atTop,∀m∈S M,m∣2*d M)
    (hb : ∀ᶠ M in atTop,∀m∈S M,0≤b m)
    (h₁ : ∀ᶠ M in atTop,1∈S M) (h₂ : ∀ᶠ M in atTop,2∈S M)
    (hcut : ∀ᶠ M in atTop,∀ᶠ n in atTop,
      |F n-finiteQuarticRawMaxBL (S M) b (2*d M) n|≤ε M) :
    ¬∃ L : ℝ,Tendsto F atTop (𝓝 L) := by
  let Q M := 2*d M
  let G M n := finiteQuarticRawMaxBL (S M) b (Q M) n
  let I M := ∑ r∈rationalGrid (Q M),gridFirstMoment (S M) b (Q M) 4 r
  let c M := LPOptimal false (rationalGrid (Q M)) (gridMassCorrection (S M) b (Q M) 0 4) (I M)
  let e M := LPOptimal false (rationalGrid (Q M)) (gridMassCorrection (S M) b (Q M) (Q M-1) 4) (I M)
  apply QuarticProfiniteTransfer.no_limit_of_progression_cutoff_gap F G ε c e Q (δ₄ b) (δ₄_pos b hb₁ hb₂) hε hcut
  · filter_upwards [hd] with M hdM
    unfold Q
    omega
  · filter_upwards [hd,hS,hdiv] with M hdM hSM hdivM
    have hQ : 0<Q M := by unfold Q; omega
    simpa only [G,c,I,add_zero] using actual_finite_quartic_maxBL_progression_limit (S M) b (Q M) 0 hQ hSM hdivM
  · filter_upwards [hd,hS,hdiv] with M hdM hSM hdivM
    have hQ : 0<Q M := by unfold Q; omega
    exact actual_finite_quartic_maxBL_progression_limit (S M) b (Q M) (Q M-1) hQ hSM hdivM
  · filter_upwards [hd,hS,hb,h₁,h₂] with M hdM hSM hbM h1M h2M
    exact actual_quartic_grid_max_LP_gap_quantitative (S M) b (d M) hdM hSM hbM h1M h2M hb₁ hb₂

#print axioms δ₄_pos
#print axioms actual_quartic_grid_max_LP_gap_quantitative
#print axioms quartic_actual_no_limit_of_uniform_prefix_cutoff
end SineResonance
