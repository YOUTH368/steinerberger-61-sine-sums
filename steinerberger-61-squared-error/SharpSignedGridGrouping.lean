/- SPDX-License-Identifier: MIT -/
import SharpSignedBLLimit
import SquareGridMeasure
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set Finset
namespace SineSharpLower
open SineSquareTail

/-- Countable support of the actual rational grid, with duplicates removed. -/
abbrev GroupedGridPoint := Set.range squareGridPoint

def groupedGridPoint (i : SquareGridIndex) : GroupedGridPoint :=
  ⟨squareGridPoint i,⟨i,rfl⟩⟩

instance groupedGridPoint_countable : Countable GroupedGridPoint :=
  Set.countable_coe_iff.mpr (Set.countable_range squareGridPoint)

/-- Signed mass at one distinct grid point: sum over all grid indices
representing that point, not pointwise clipping of signed weights. -/
def groupedSignedMass (b : ℕ→ℝ) (r : GroupedGridPoint) : ℝ :=
  ∑' i : ↑(groupedGridPoint ⁻¹' ({r}:Set GroupedGridPoint)),squareGridWeight b i.1.1

theorem signedGridWeight_abs_eq (b : ℕ→ℝ) (z : ℕ×ℕ) :
    |squareGridWeight b z|=squareGridWeight (fun i=>|b i|) z := by
  unfold squareGridWeight
  rw [abs_div,abs_mul,abs_of_nonneg (by positivity : 0≤2*max ((z.1:ℝ)+1) ((z.2:ℝ)+1))]

theorem signedGridSigma_abs_summable (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|)) :
    Summable (fun i : SquareGridIndex=>|squareGridWeight b i.1|) := by
  simp_rw [signedGridWeight_abs_eq]
  exact squareGridSigma_summable (fun i=>|b i|) (fun _=>abs_nonneg _) hb

theorem groupedSignedMass_abs_summable (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|)) :
    Summable (fun r : GroupedGridPoint=>|groupedSignedMass b r|) := by
  have hs := signedGridSigma_abs_summable b hb
  have hG := (hs.hasSum.tsum_fiberwise groupedGridPoint).summable
  apply hG.of_nonneg_of_le (fun _=>abs_nonneg _)
  intro r
  have hf := hs.subtype (groupedGridPoint ⁻¹' ({r}:Set GroupedGridPoint))
  have hn : Summable (fun i : ↑(groupedGridPoint ⁻¹' ({r}:Set GroupedGridPoint))=>‖squareGridWeight b i.1.1‖) := by
    rw [show (fun i : ↑(groupedGridPoint ⁻¹' ({r}:Set GroupedGridPoint))=>‖squareGridWeight b i.1.1‖)=
      (fun i=>|squareGridWeight b i.1.1|) by funext i; exact Real.norm_eq_abs _]
    exact hf
  unfold groupedSignedMass
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn

theorem signedGridSigma_test_summable (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (ψ : ℝ→ℝ) (G : ℝ) (_hG : 0≤G) (hψ : ∀ x, |ψ x|≤G) :
    Summable (fun i : SquareGridIndex=>squareGridWeight b i.1*ψ (squareGridPoint i)) := by
  apply Summable.of_abs
  apply ((signedGridSigma_abs_summable b hb).mul_right G).of_nonneg_of_le (fun _=>abs_nonneg _)
  intro i
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hψ _) (abs_nonneg _)

theorem signedGridEval_eq_sigma_tsum (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (ψ : ℝ→ℝ) (G : ℝ) (hG : 0≤G) (hψ : ∀ x, |ψ x|≤G) :
    squareGridEval b ψ=∑' i : SquareGridIndex,squareGridWeight b i.1*ψ (squareGridPoint i) := by
  have hs := signedGridSigma_test_summable b hb ψ G hG hψ
  rw [hs.tsum_sigma' (fun _=>Summable.of_finite)]
  unfold squareGridEval
  apply tsum_congr
  intro z
  rw [tsum_fintype]
  change _=(∑ r : Fin ((z.1+1).gcd (z.2+1)),squareGridWeight b z*ψ ((r.val:ℝ)/(((z.1+1).gcd (z.2+1):ℕ):ℝ)))
  rw [← Finset.mul_sum]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun r : ℕ=>ψ ((r:ℝ)/(((z.1+1).gcd (z.2+1):ℕ):ℝ))) _).symm

/-- Exact regrouping of the absolutely convergent signed-grid
functional into distinct rational atoms. -/
theorem signedGridEval_eq_grouped_tsum (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (ψ : ℝ→ℝ) (G : ℝ) (hG : 0≤G) (hψ : ∀ x, |ψ x|≤G) :
    squareGridEval b ψ=∑' r : GroupedGridPoint,groupedSignedMass b r*ψ r.1 := by
  have hs := signedGridSigma_test_summable b hb ψ G hG hψ
  rw [signedGridEval_eq_sigma_tsum b hb ψ G hG hψ,← (hs.hasSum.tsum_fiberwise groupedGridPoint).tsum_eq]
  apply tsum_congr
  intro r
  have he (i : ↑(groupedGridPoint ⁻¹' ({r}:Set GroupedGridPoint))) : squareGridPoint i.1=r.1 :=
    congrArg Subtype.val i.2
  change (∑' i : ↑(groupedGridPoint ⁻¹' ({r}:Set GroupedGridPoint)),squareGridWeight b i.1.1*ψ (squareGridPoint i.1))=_
  simp_rw [he]
  rw [tsum_mul_right]
  rfl

/-- The grid points lie in [0,1), avoiding duplicate torus endpoints. -/
theorem squareGridPoint_mem (i : SquareGridIndex) : squareGridPoint i∈Ico (0:ℝ) 1 := by
  unfold squareGridPoint
  have hg : 0<(((i.1.1+1).gcd (i.1.2+1):ℕ):ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
  refine ⟨by positivity,(div_lt_iff₀ hg).2 ?_⟩
  rw [one_mul]
  exact_mod_cast i.2.isLt

theorem groupedGridPoint_mem (r : GroupedGridPoint) : r.1∈Ico (0:ℝ) 1 := by
  obtain ⟨i,hi⟩ := r.2
  rw [← hi]
  exact squareGridPoint_mem i

#print axioms groupedSignedMass_abs_summable
#print axioms signedGridEval_eq_grouped_tsum
#print axioms groupedGridPoint_mem
end SineSharpLower
