/- SPDX-License-Identifier: MIT -/
import PhaseThreeFiniteWeighted
set_option warningAsError true
noncomputable section
open Finset
open scoped BigOperators
namespace NormalizedQuarticGap

def phaseThreeExcessWeight (B:ℝ) (q:ℕ) : ℝ :=
  if q=5 then B else if 9≤q then 6*B else 0

theorem phaseThreeExcessWeight_nonneg (B:ℝ) (q:ℕ) (hB:0≤B) :
  0≤phaseThreeExcessWeight B q := by
  unfold phaseThreeExcessWeight
  by_cases h5:q=5
  · rw [if_pos h5]; exact hB
  · rw [if_neg h5]
    by_cases h9:9≤q
    · rw [if_pos h9]; exact mul_nonneg (by norm_num) hB
    · rw [if_neg h9]

theorem phaseThreeWeighted_abs_le_excess (s:Finset ℕ) (w:ℕ→ℝ) (q a:ℕ)
    (hq:0<q) (hw:∀ k∈s,0≤w k)
    (h1:q=1→∀ k∈s,w k=0)
    (h2:q=2→∀ k∈s,w k=0∨Real.sin (((k+1)*a:ℕ)*Real.pi/2)≠0)
    (h3:q=3→∀ k∈s,w k=0∨Real.sin (((k+1)*a:ℕ)*Real.pi/3)≠0) :
    |phaseThreeWeighted s w q a|≤weightedBase s w+phaseThreeExcessWeight (weightedBase s w) q := by
  have hB : 0≤weightedBase s w := by
    unfold weightedBase
    exact mul_nonneg (by norm_num) (sum_nonneg hw)
  by_cases h9:9≤q
  · unfold phaseThreeExcessWeight
    rw [if_neg (by omega : q≠5),if_pos h9]
    have h := phaseThreeWeighted_abs_bound s w q a 7 hw (fun _ _=>phaseSeven_abs_le _)
    linarith
  have hc:q=1∨q=2∨q=3∨q=4∨q=5∨q=6∨q=7∨q=8 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hzero : (∑ k∈s,w k)=0 := Finset.sum_eq_zero (h1 rfl)
    have hzero' : (∑ k∈s,w k*phaseSeven (((k+1)*a:ℕ)*Real.pi/(1:ℝ)))=0 :=
      Finset.sum_eq_zero (fun k hk=>by rw [h1 rfl k hk,zero_mul])
    unfold phaseThreeWeighted weightedBase
    norm_num only [Nat.cast_one]
    rw [hzero,hzero']
    norm_num [phaseThreeExcessWeight]
  · rw [phaseThreeWeighted_q2 s w a (h2 rfl),abs_neg,abs_of_nonneg hB]
    simp [phaseThreeExcessWeight]
  · rw [phaseThreeWeighted_q3 s w a (h3 rfl),abs_of_nonneg hB]
    simp [phaseThreeExcessWeight]
  · simpa [phaseThreeExcessWeight] using
      phaseThreeWeighted_abs_bound s w 4 a 1 hw (fun k _=>phaseSeven_q4 _)
  · have hh:=phaseThreeWeighted_abs_bound s w 5 a 2 hw (fun k _=>phaseSeven_q5 _)
    simp [phaseThreeExcessWeight]
    linarith
  · simpa [phaseThreeExcessWeight] using
      phaseThreeWeighted_abs_bound s w 6 a 1 hw (fun k _=>phaseSeven_q6 _)
  · have hh:=phaseThreeWeighted_abs_bound s w 7 a 0 hw (fun k _=>by
      norm_num only [Nat.cast_ofNat]
      rw [phaseSeven_q7 _]
      simp)
    simp [phaseThreeExcessWeight] at hh ⊢
    rw [hh,abs_zero]
    exact hB
  · simpa [phaseThreeExcessWeight] using
      phaseThreeWeighted_abs_bound s w 8 a 1 hw (fun k _=>phaseSeven_q8 _)

#print axioms phaseThreeExcessWeight_nonneg
#print axioms phaseThreeWeighted_abs_le_excess
end NormalizedQuarticGap
