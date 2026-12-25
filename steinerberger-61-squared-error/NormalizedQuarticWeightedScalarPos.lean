/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticWeightedScalar
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate SingleModeSuperquadratic
theorem scalarWeighted_positive_upper :
    (∫ x in Ioi (0:ℝ),x*scalarPow 4 x) ≤ 3/4+(3/5:ℝ)^4/2+(3/2)*(4/5)^4+2 := by
  let f := fun x:ℝ=>x*scalarPow 4 x
  have hI : IntegrableOn f (Ioi 0) := by
    apply scalarWeighted_integrable.integrableOn.congr_fun _ measurableSet_Ioi
    intro x hx
    change |x| * scalarPow 4 x=x*scalarPow 4 x
    rw [abs_of_pos hx]
  have hu : Ioi (0:ℝ)=Ioc 0 1 ∪ Ioc 1 2 ∪ Ioi 2 := by
    ext x
    simp only [mem_Ioi,mem_union,mem_Ioc]
    constructor
    · intro h
      by_cases h1 : x ≤ 1
      · exact Or.inl (Or.inl ⟨h,h1⟩)
      · by_cases h2:x ≤ 2
        · exact Or.inl (Or.inr ⟨lt_of_not_ge h1,h2⟩)
        · exact Or.inr (lt_of_not_ge h2)
    · rintro ((h|h)|h)
      · exact h.1
      · linarith [h.1]
      · linarith
  have h1 : Disjoint (Ioc (0:ℝ) 1) (Ioc 1 2) := Set.disjoint_left.2 (by intro x h1 h2; exact (not_lt_of_ge h1.2) h2.1)
  have h2 : Disjoint (Ioc (0:ℝ) 1 ∪ Ioc 1 2) (Ioi 2) := Set.disjoint_left.2 (by
    intro x h1 h2; rcases h1 with h|h<;> linarith [h.2,show 2 < x from h2])
  have hne := scalarWeighted_near_bound
  have hmid := scalarWeighted_mid_bound
  have hfar := scalarWeighted_far_bound
  change (∫ x in Ioi (0:ℝ), f x) ≤ _
  have hA : IntegrableOn f (Ioc (0:ℝ) 1) := hI.mono_set (fun _ hx=>hx.1)
  have hB : IntegrableOn f (Ioc (1:ℝ) 2) := hI.mono_set (fun x hx=>show 0 < x from lt_trans (by norm_num) hx.1)
  have hC : IntegrableOn f (Ioi (2:ℝ)) := hI.mono_set (fun x hx=>show 0 < x from lt_trans (by norm_num) hx)
  have hAB : IntegrableOn f (Ioc (0:ℝ) 1 ∪ Ioc 1 2) := hA.union hB
  rw [hu,setIntegral_union h2 measurableSet_Ioi hAB hC,
    setIntegral_union h1 measurableSet_Ioc hA hB,integral_Ioc_eq_integral_Ioo]
  unfold f
  linarith

#print axioms scalarWeighted_positive_upper
end NormalizedQuarticGap
