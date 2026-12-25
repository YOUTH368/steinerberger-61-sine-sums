/- SPDX-License-Identifier: MIT -/
import UniformFiniteUltraB2
import UniformFiniteUltraB3
import NormalizedQuarticSumUltraScalarOnly
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate NormalizedQuarticBox
/-- Unconditional finite Fourier precursor of the Ultra scalar gap:
both strong cubic correction caps hold in every prefix from M=48 on. -/
theorem eventually_truncatedB_ultra_both :
    ∀ᶠ M in atTop, sumUltraB2Lower≤truncatedB M 2 ∧ sumUltraB3Lower≤truncatedB M 3 := by
  filter_upwards [eventually_ge_atTop (48:ℕ)] with M hM
  exact ⟨truncatedB_two_ultra_lower M (by omega),truncatedB_three_ultra_lower M hM⟩


#print axioms eventually_truncatedB_ultra_both
end NormalizedQuarticGap
