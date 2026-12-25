/- SPDX-License-Identifier: MIT -/
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Algebra.Order.Group
set_option warningAsError true
noncomputable section
open Filter
open scoped Topology

namespace SineResonance

/-- If F shadows G to vanishing metric error and G converges along a
subsequence, so does F. This is proved generically to avoid all unfolding
of the specific BL measure and inverse-limit definitions. -/
theorem tendsto_of_metric_shadow {X:Type*} [PseudoMetricSpace X]
    {ι:Type*} {l:Filter ι} (f g:ι→X) (a:X)
    (hg:Tendsto g l (𝓝 a))
    (hfg:Tendsto (fun i=>dist (f i) (g i)) l (𝓝 0)) :
    Tendsto f l (𝓝 a) := by
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero (fun _=>dist_nonneg) (fun i=>dist_triangle (f i) (g i) a) ?_
  have hga : Tendsto (fun i=>dist (g i) a) l (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hg
  simpa only [add_zero] using hfg.add hga

end SineResonance
#print axioms SineResonance.tendsto_of_metric_shadow
