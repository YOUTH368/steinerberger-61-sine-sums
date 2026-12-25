/- SPDX-License-Identifier: MIT -/
import UniformFiniteUltraTerm
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate NormalizedQuarticBox
theorem truncatedB_lower_by_uniform_cubes (M q:ℕ) (hq:0<q) (s:Finset ℕ) (hsM:s⊆Finset.range M)
    (W J:ℝ) (hW:0≤W) (hJ:0≤J) (hWq:W≤qWeightMass q)
    (hdiv:∀ k∈s,¬q∣k+1)
    (hC:∀k∈s,J≤∫y,finiteResProfile (prefixModes (M/q)) (fullResWeight q) y^3*Real.cos
      (2*Real.pi*((((k+1):ℕ):ℝ)/(q:ℝ))*y)) :
    2*(W^3/(q:ℝ)*J)*(∑ k∈s, (14/11:ℝ)/(4*((k+1:ℕ):ℝ)^2-1))≤truncatedB M q := by
  have hterm (k:ℕ) (hk:k∈s) :
      (W^3/(q:ℝ)*J)*((14/11:ℝ)/(4*((k+1:ℕ):ℝ)^2-1))≤truncatedBTerm M q k :=
    truncatedBTerm_uniform_lower M q k hq W J hW hJ hWq (hdiv k hk) (hC k hk)
  have hs : (W^3/(q:ℝ)*J)*(∑ k∈s, (14/11:ℝ)/(4*((k+1:ℕ):ℝ)^2-1))≤∑ k∈s,truncatedBTerm M q k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have ht : (∑ k∈s,truncatedBTerm M q k)≤∑ k∈Finset.range M,truncatedBTerm M q k :=
    sum_le_sum_of_subset_of_nonneg hsM (f:=truncatedBTerm M q) (fun k _ _=>(truncatedBTerm_bounds M q k hq).1)
  unfold truncatedB
  rw [mul_assoc (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (hs.trans ht) (by norm_num : (0:ℝ)≤2)


#print axioms truncatedB_lower_by_uniform_cubes
end NormalizedQuarticGap
