/- SPDX-License-Identifier: MIT -/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option warningAsError true
noncomputable section
open Filter
open scoped Topology
namespace SingleModeSuperquadratic

/-- Abstract limit assembly for sum-budget BL: the mass test and arbitrarily
small clipped-distance tests supply the sharp lower limits. Sequence inputs
are already rescaled. No assertion is made here about the actual kernels. -/
theorem tendsto_sum_budget_of_clipped_tests
    (D a b : ℕ→ℝ) (A B : ℝ) (hB : 0<B)
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hu : ∀ᶠ n in atTop, D n≤max (a n) (b n))
    (hMass : ∀ᶠ n in atTop, a n≤D n)
    (hClip : ∀ ε:ℝ,0<ε → ∃ t:ℕ→ℝ, Tendsto t atTop (𝓝 (B/(1+ε))) ∧
      (∀ᶠ n in atTop,t n≤D n)) :
    Tendsto D atTop (𝓝 (max A B)) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    by_cases h : x<A
    · filter_upwards [(tendsto_order.1 ha).1 x h,hMass] with n hn hmn
      exact hn.trans_le hmn
    · have hxB : x<B := by
        have hh := lt_max_iff.mp hx
        exact hh.resolve_left h
      let ε : ℝ := (B-max x 0)/(2*(max x 0+1))
      have hx0 : 0≤max x 0 := le_max_right _ _
      have hxB' : max x 0<B := max_lt hxB hB
      have hε : 0<ε := by unfold ε;positivity
      have hxd : x<B/(1+ε) := by
        apply (lt_div_iff₀ (by positivity : 0<1+ε)).2
        have hεeq : ε*(2*(max x 0+1))=B-max x 0 := by
          unfold ε
          exact div_mul_cancel₀ _ (by positivity)
        have hε0 : 0≤ε := hε.le
        have hxmax : x≤max x 0 := le_max_left _ _
        have h1 : max x 0*(1+ε)<B := by nlinarith
        exact (mul_le_mul_of_nonneg_right hxmax (by positivity)).trans_lt h1
      obtain ⟨t,ht,hbound⟩ := hClip ε hε
      filter_upwards [(tendsto_order.1 ht).1 x hxd,hbound] with n hn hDn
      exact hn.trans_le hDn
  · intro x hx
    have hA : A<x := (max_lt_iff.mp hx).1
    have hB' : B<x := (max_lt_iff.mp hx).2
    filter_upwards [(tendsto_order.1 ha).2 x hA,(tendsto_order.1 hb).2 x hB',hu] with n han hbn hun
    exact hun.trans_lt (max_lt han hbn)

/-- Max-budget counterpart when a single admissible test realizes the sum
of mass and transport discrepancy. Inputs are rescaled as above. -/
theorem tendsto_max_budget_of_joint_test
    (D a b : ℕ→ℝ) (A B : ℝ)
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hu : ∀ᶠ n in atTop,D n≤a n+b n)
    (hl : ∀ᶠ n in atTop,a n+b n≤D n) : Tendsto D atTop (𝓝 (A+B)) := by
  apply Filter.Tendsto.congr' _ (ha.add hb)
  filter_upwards [hu,hl] with n hn hn'
  exact le_antisymm hn' hn

/-- Positive mass and moment limits convert the normalized transport
coefficient to the ratio of their limiting constants. -/
theorem tendsto_normalized_transport
    (mass transport : ℕ→ℝ) (C A : ℝ) (hC : 0<C)
    (hm : Tendsto mass atTop (𝓝 C)) (ht : Tendsto transport atTop (𝓝 A)) :
    Tendsto (fun n=>transport n/mass n) atTop (𝓝 (A/C)) :=
  ht.div hm hC.ne'

#print axioms tendsto_sum_budget_of_clipped_tests
#print axioms tendsto_max_budget_of_joint_test
#print axioms tendsto_normalized_transport
end SingleModeSuperquadratic
