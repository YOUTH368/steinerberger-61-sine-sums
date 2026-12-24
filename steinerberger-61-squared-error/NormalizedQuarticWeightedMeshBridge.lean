/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticWeightedMeshData
import NormalizedQuarticWeightedIntegralGrid
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped BigOperators Interval
namespace NormalizedQuarticGap

def weightedMeshScale (j : ℕ) : ℝ := 2^j/4096
def weightedMeshPoint (j i : ℕ) : ℝ := weightedMeshScale j*(256+i)/256
def weightedMeshUpper (j i : ℕ) : ℝ := ((weightedMeshRow j)[i]! : ℝ)/1000000

theorem weightedMeshPoint_zero (j : ℕ) : weightedMeshPoint j 0=weightedMeshScale j := by
  unfold weightedMeshPoint
  norm_num

theorem weightedMeshPoint_last (j : ℕ) : weightedMeshPoint j 256=weightedMeshScale (j+1) := by
  unfold weightedMeshPoint weightedMeshScale
  push_cast
  rw [pow_succ]
  ring

theorem weightedMeshPoint_pos (j i : ℕ) : 0<weightedMeshPoint j i := by
  unfold weightedMeshPoint weightedMeshScale
  positivity

theorem weightedMeshPoint_mono (j i : ℕ) : weightedMeshPoint j i≤weightedMeshPoint j (i+1) := by
  unfold weightedMeshPoint
  push_cast
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul_of_nonneg_left (by linarith) (by unfold weightedMeshScale; positivity)

theorem weightedMeshRow_sum (j : ℕ) (hj : j<17) :
    (∑i∈range 256, ((weightedMeshRow j)[i]! : ℕ)^4*(513+2*i)) = weightedMeshExpected j := by
  rw [←zero_add (∑i∈range 256, ((weightedMeshRow j)[i]! : ℕ)^4*(513+2*i))]
  rw [←NormalizedQuarticBox.foldl_range_eq_sum]
  exact weightedMeshRowSum_eq j hj

theorem weightedMeshBand_cap (H : ℝ→ℝ) (j : ℕ) (hj:j<17)
    (hI : ∀i<256,IntervalIntegrable (fun x=>x*|H x|^4) volume (weightedMeshPoint j i) (weightedMeshPoint j (i+1)))
    (hW : ∀i<256,∀x∈Icc (weightedMeshPoint j i) (weightedMeshPoint j (i+1)), |H x|≤weightedMeshUpper j i) :
    (∫ x in weightedMeshScale j..weightedMeshScale (j+1),x*|H x|^4) ≤
      ((weightedMeshExpected j:ℝ)*2^(2*j))/(weightedMeshDenominator:ℝ) := by
  have hs := weightedQuartic_grid_cap H (weightedMeshPoint j) (weightedMeshUpper j) 256
    (fun i _=> (weightedMeshPoint_pos j i).le)
    (fun i _=> weightedMeshPoint_mono j i)
    (fun i hi=>hI i (Finset.mem_Ico.mp hi).2)
    (fun i hi=>hW i (Finset.mem_Ico.mp hi).2)
  rw [weightedMeshPoint_zero,weightedMeshPoint_last] at hs
  refine hs.trans_eq ?_
  have he : ∀i:ℕ,(weightedMeshUpper j i)^4*((weightedMeshPoint j (i+1))^2-(weightedMeshPoint j i)^2)/2 =
      (((weightedMeshRow j)[i]! : ℝ)^4*(513+2*(i:ℝ)))*(2^(2*j):ℝ)/(weightedMeshDenominator:ℝ) := by
    intro i
    unfold weightedMeshUpper weightedMeshPoint weightedMeshScale weightedMeshDenominator weightedMeshD
    push_cast
    rw [Nat.mul_comm 2 j,pow_mul]
    ring
  simp_rw [he]
  rw [Nat.Ico_zero_eq_range,←Finset.sum_div,←Finset.sum_mul]
  congr 1
  congr 1
  exact_mod_cast weightedMeshRow_sum j hj

theorem weightedMeshWhole_cap (H : ℝ→ℝ)
    (hI : ∀j<17,IntervalIntegrable (fun x=>x*|H x|^4) volume (weightedMeshScale j) (weightedMeshScale (j+1)))
    (hIcell : ∀j<17,∀i<256,IntervalIntegrable (fun x=>x*|H x|^4) volume (weightedMeshPoint j i) (weightedMeshPoint j (i+1)))
    (hW : ∀j<17,∀i<256,∀x∈Icc (weightedMeshPoint j i) (weightedMeshPoint j (i+1)), |H x|≤weightedMeshUpper j i) :
    (∫ x in (1/4096:ℝ)..32,x*|H x|^4) < 103/50 := by
  have h0 : weightedMeshScale 0 = 1/4096 := by norm_num [weightedMeshScale]
  have h17 : weightedMeshScale 17 = 32 := by norm_num [weightedMeshScale]
  rw [←h0,←h17,←intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=weightedMeshScale)
    (Nat.zero_le 17) (fun j hj=>hI j hj.2)]
  calc
    _ ≤ ∑ j∈Finset.Ico 0 17,((weightedMeshExpected j:ℝ)*2^(2*j))/(weightedMeshDenominator:ℝ) :=
      sum_le_sum (fun j hj=>weightedMeshBand_cap H j (Finset.mem_Ico.mp hj).2 (hIcell j (Finset.mem_Ico.mp hj).2) (hW j (Finset.mem_Ico.mp hj).2))
    _ = (weightedMeshNumerator:ℝ)/(weightedMeshDenominator:ℝ) := by
      rw [Nat.Ico_zero_eq_range,←Finset.sum_div]
      congr 1
      have he : (∑j∈range 17,weightedMeshExpected j*2^(2*j))=weightedMeshNumerator := by
        unfold weightedMeshNumerator
        rw [NormalizedQuarticBox.foldl_range_eq_sum,zero_add]
      exact_mod_cast he
    _ < 103/50 := by
      have hd : (0:ℝ)<weightedMeshDenominator := by norm_num [weightedMeshDen_exact]
      have h : (50:ℝ)*weightedMeshNumerator<103*weightedMeshDenominator := by exact_mod_cast weightedMeshCap
      apply (div_lt_iff₀ hd).2
      linarith
#print axioms weightedMeshBand_cap
#print axioms weightedMeshWhole_cap
end NormalizedQuarticGap
