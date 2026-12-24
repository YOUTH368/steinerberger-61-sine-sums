/- SPDX-License-Identifier: MIT -/
import ActualFiniteRationalPhase
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology
namespace SineResonance
open SineSquareTail Stein61Rate SingleModeSuperquadratic

/-- Quartic first variation for actual finite sums at any rational center,
along any residue progression, including cross-frequency phase effects. -/
theorem actual_finite_mode_quartic_correction (S : Finset ℕ) (b : ℕ→ℝ)
    (Q h j : ℕ) (hQ : 0<Q) (hm : ∀m∈S,0<m) (y : ℝ) (hy : y≠0) :
    let F (k : ℕ) := ∑ m∈S,b m*cosTailError (Q*k+j)
      ((m:ℝ)*((h:ℝ)/(Q:ℝ)+y/((Q*k+j:ℕ):ℝ)))
    let H := ∑ m∈S,b m*modeMicroscopicProfile Q h m y
    let R := ∑ m∈S,b m*modeMicroscopicCorrection Q h j m y
    Tendsto (fun k=>((Q*k+j:ℕ):ℝ)*(F k^4-H^4)) atTop (𝓝 (4*H^3*R)) := by
  dsimp only
  let F (k : ℕ) := ∑ m∈S,b m*cosTailError (Q*k+j)
    ((m:ℝ)*((h:ℝ)/(Q:ℝ)+y/((Q*k+j:ℕ):ℝ)))
  let H := ∑ m∈S,b m*modeMicroscopicProfile Q h m y
  let R := ∑ m∈S,b m*modeMicroscopicCorrection Q h j m y
  change Tendsto (fun k=>((Q*k+j:ℕ):ℝ)*(F k^4-H^4)) atTop (𝓝 (4*H^3*R))
  have hR : Tendsto (fun k=>((Q*k+j:ℕ):ℝ)*(F k-H)) atTop (𝓝 R) :=
    actual_finite_mode_first_correction S b Q h j hQ hm y hy
  have hn : Tendsto (fun k=>((Q*k+j:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (progression_tendsto Q j hQ)
  have h0 : Tendsto (fun k=>F k-H) atTop (𝓝 0) := by
    have hh := hR.mul (tendsto_inv_atTop_zero.comp hn)
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop (0:ℝ))] with k hk
    change ((Q*k+j:ℕ):ℝ)*(F k-H)*((Q*k+j:ℕ):ℝ)⁻¹=F k-H
    field_simp [hk.ne']
  have hF : Tendsto F atTop (𝓝 H) := by
    have hh := h0.add (tendsto_const_nhds (x:=H))
    simpa only [zero_add,sub_add_cancel] using hh
  have hp := ((hF.pow 3).add ((hF.pow 2).mul (tendsto_const_nhds (x:=H)))).add
    ((hF.mul (tendsto_const_nhds (x:=H^2))).add (tendsto_const_nhds (x:=H^3)))
  have hc := hR.mul hp
  have he : R*(H^3+H^2*H+(H*H^2+H^3)) = 4*H^3*R := by ring
  rw [he] at hc
  exact hc.congr (fun k=>by ring)

#print axioms actual_finite_mode_quartic_correction
end SineResonance
