/- SPDX-License-Identifier: MIT -/
import ActualBandCubicLimit
import PositiveBandMonotone
set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace SineResonance
open SineSquareTail

/-- Transfer of exact finite band Fourier inversion, when supplied, to strict
positivity of the original public profile's cubic cosine coefficient.
The premise deliberately isolates the remaining finite inversion identity. -/
theorem actual_profile_cube_cos_positive_of_finite_inversion
    (a : ℕ) (ha : 0<a) (ξ : ℝ)
    (hInv : ∀ᶠ n in atTop, (∫ y,bandProfile a (a+n) y^3*Real.cos (2*Real.pi*ξ*y))=
      bandTriple (a:ℝ) ((a+n:ℕ):ℝ) ξ) :
    0 < ∫ y,(-cosTailErrorProfile ((a:ℝ)*y))^3*Real.cos (2*Real.pi*ξ*y) := by
  obtain ⟨c,hc,hB⟩ := bandTriple_eventually_positive (a:ℝ) ξ (by exact_mod_cast ha)
  have hn : Tendsto (fun n : ℕ=>((a+n:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n=>Nat.le_add_left n a) tendsto_id)
  have hL := actual_band_cubic_cos_tendsto a ha ξ
  refine hc.trans_le (ge_of_tendsto hL ?_)
  filter_upwards [hInv,hn.eventually hB] with n hEq hpos
  exact hEq.symm ▸ hpos

#print axioms actual_profile_cube_cos_positive_of_finite_inversion
end SineResonance
