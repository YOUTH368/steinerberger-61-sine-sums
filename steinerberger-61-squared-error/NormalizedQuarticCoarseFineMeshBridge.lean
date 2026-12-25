/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarseFineMeshData
import NormalizedQuarticWeightedIntegralGrid
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped BigOperators Interval
namespace NormalizedQuarticGap

def coarseFineMeshScale (j : ℕ) : ℝ := 2^j/4096
def coarseFineMeshPoint (j i : ℕ) : ℝ := coarseFineMeshScale j*(128+i)/128
def coarseFineMeshUpper (j i : ℕ) : ℝ := (coarseFineCap j i : ℝ)/1000000

theorem coarseFineMeshPoint_zero (j : ℕ) : coarseFineMeshPoint j 0=coarseFineMeshScale j := by
  unfold coarseFineMeshPoint
  norm_num

theorem coarseFineMeshPoint_last (j : ℕ) : coarseFineMeshPoint j 128=coarseFineMeshScale (j+1) := by
  unfold coarseFineMeshPoint coarseFineMeshScale
  push_cast
  rw [pow_succ]
  ring

theorem coarseFineMeshPoint_pos (j i : ℕ) : 0<coarseFineMeshPoint j i := by
  unfold coarseFineMeshPoint coarseFineMeshScale
  positivity

theorem coarseFineMeshPoint_mono (j i : ℕ) : coarseFineMeshPoint j i≤coarseFineMeshPoint j (i+1) := by
  unfold coarseFineMeshPoint
  push_cast
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul_of_nonneg_left (by linarith) (by unfold coarseFineMeshScale; positivity)

theorem coarseFineMeshRow_sum (j : ℕ) (hj : j<16) :
    (∑i∈range 128, (coarseFineCap j i : ℕ)^4*(257+2*i)) = coarseFineExpected j := by
  rw [←zero_add (∑i∈range 128, (coarseFineCap j i : ℕ)^4*(257+2*i))]
  rw [←NormalizedQuarticBox.foldl_range_eq_sum]
  exact coarseFineRowSum_eq j hj

theorem coarseFineMeshBand_cap (H : ℝ→ℝ) (j : ℕ) (hj:j<16)
    (hI : ∀i<128,IntervalIntegrable (fun x=>x*|H x|^4) volume (coarseFineMeshPoint j i) (coarseFineMeshPoint j (i+1)))
    (hW : ∀i<128,∀x∈Icc (coarseFineMeshPoint j i) (coarseFineMeshPoint j (i+1)), |H x|≤coarseFineMeshUpper j i) :
    (∫ x in coarseFineMeshScale j..coarseFineMeshScale (j+1),x*|H x|^4) ≤
      ((coarseFineExpected j:ℝ)*2^(2*j))/(coarseFineDenominator:ℝ) := by
  have hs := weightedQuartic_grid_cap H (coarseFineMeshPoint j) (coarseFineMeshUpper j) 128
    (fun i _=> (coarseFineMeshPoint_pos j i).le)
    (fun i _=> coarseFineMeshPoint_mono j i)
    (fun i hi=>hI i (Finset.mem_Ico.mp hi).2)
    (fun i hi=>hW i (Finset.mem_Ico.mp hi).2)
  rw [coarseFineMeshPoint_zero,coarseFineMeshPoint_last] at hs
  refine hs.trans_eq ?_
  have he : ∀i:ℕ,(coarseFineMeshUpper j i)^4*((coarseFineMeshPoint j (i+1))^2-(coarseFineMeshPoint j i)^2)/2 =
      ((coarseFineCap j i : ℝ)^4*(257+2*(i:ℝ)))*(2^(2*j):ℝ)/(coarseFineDenominator:ℝ) := by
    intro i
    unfold coarseFineMeshUpper coarseFineMeshPoint coarseFineMeshScale coarseFineDenominator
    push_cast
    rw [Nat.mul_comm 2 j,pow_mul]
    ring
  simp_rw [he]
  rw [Nat.Ico_zero_eq_range,←Finset.sum_div,←Finset.sum_mul]
  congr 1
  congr 1
  exact_mod_cast coarseFineMeshRow_sum j hj

theorem coarseFineMeshWhole_cap (H : ℝ→ℝ)
    (hI : ∀j<16,IntervalIntegrable (fun x=>x*|H x|^4) volume (coarseFineMeshScale j) (coarseFineMeshScale (j+1)))
    (hIcell : ∀j<16,∀i<128,IntervalIntegrable (fun x=>x*|H x|^4) volume (coarseFineMeshPoint j i) (coarseFineMeshPoint j (i+1)))
    (hW : ∀j<16,∀i<128,∀x∈Icc (coarseFineMeshPoint j i) (coarseFineMeshPoint j (i+1)), |H x|≤coarseFineMeshUpper j i) :
    (∫ x in (1/4096:ℝ)..16,x*|H x|^4) < 219/100 := by
  have h0 : coarseFineMeshScale 0 = 1/4096 := by norm_num [coarseFineMeshScale]
  have h16 : coarseFineMeshScale 16 = 16 := by norm_num [coarseFineMeshScale]
  rw [←h0,←h16,←intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=coarseFineMeshScale)
    (Nat.zero_le 16) (fun j hj=>hI j hj.2)]
  calc
    _ ≤ ∑ j∈Finset.Ico 0 16,((coarseFineExpected j:ℝ)*2^(2*j))/(coarseFineDenominator:ℝ) :=
      sum_le_sum (fun j hj=>coarseFineMeshBand_cap H j (Finset.mem_Ico.mp hj).2 (hIcell j (Finset.mem_Ico.mp hj).2) (hW j (Finset.mem_Ico.mp hj).2))
    _ = (coarseFineNumerator:ℝ)/(coarseFineDenominator:ℝ) := by
      rw [Nat.Ico_zero_eq_range,←Finset.sum_div]
      congr 1
      have he : (∑j∈range 16,coarseFineExpected j*2^(2*j))=coarseFineNumerator := by
        unfold coarseFineNumerator
        rw [NormalizedQuarticBox.foldl_range_eq_sum,zero_add]
      exact_mod_cast he
    _ < 219/100 := by
      have hd : (0:ℝ)<coarseFineDenominator := by norm_num [coarseFineDen_exact]
      have h : (100:ℝ)*coarseFineNumerator<219*coarseFineDenominator := by exact_mod_cast coarseFineTotalCap
      apply (div_lt_iff₀ hd).2
      linarith
#print axioms coarseFineMeshBand_cap
#print axioms coarseFineMeshWhole_cap
end NormalizedQuarticGap
