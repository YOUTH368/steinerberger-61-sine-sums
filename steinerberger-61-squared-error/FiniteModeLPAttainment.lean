/- SPDX-License-Identifier: MIT -/
import FiniteModeBLLimitAssembly
import Mathlib.Topology.Order.Compact
set_option warningAsError true
noncomputable section
open Set Filter Finset
open scoped Topology BigOperators
namespace SingleModeSuperquadratic
open Stein61 Stein61Rate Stein61Fourier SineSquareTail

abbrev RootData := ℝ×ℝ×(ℝ→ℝ)

theorem rootData_budget_closed (sum : Bool) : IsClosed {q : RootData | BLBudget sum q.1 q.2.1} := by
  have hG0 : IsClosed {q : RootData|0≤q.1} := isClosed_le continuous_const continuous_fst
  have hL0 : IsClosed {q : RootData|0≤q.2.1} := isClosed_le continuous_const continuous_snd.fst
  have hG1 : IsClosed {q : RootData|q.1≤1} := isClosed_le continuous_fst continuous_const
  have hL1 : IsClosed {q : RootData|q.2.1≤1} := isClosed_le continuous_snd.fst continuous_const
  have hSum : IsClosed {q : RootData|q.1+q.2.1≤1} := isClosed_le (continuous_fst.add continuous_snd.fst) continuous_const
  cases sum
  · simpa [BLBudget,Set.ofPred_and] using hG0.inter (hL0.inter (hG1.inter hL1))
  · simpa [BLBudget,Set.ofPred_and] using hG0.inter (hL0.inter (hG1.inter (hL1.inter hSum)))

theorem rootData_eval_continuous (r : ℝ) : Continuous (fun q : RootData=>q.2.2 r) :=
  (continuous_apply r).comp continuous_snd.snd

theorem rootData_feasible_closed (sum : Bool) (s : Finset ℝ) :
    IsClosed {q : RootData|LPFeasible sum s q.1 q.2.1 q.2.2} := by
  unfold LPFeasible
  rw [Set.ofPred_and]
  apply (rootData_budget_closed sum).inter
  rw [Set.ofPred_and]
  apply IsClosed.inter
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun r=>isClosed_iInter fun _=>isClosed_le (rootData_eval_continuous r).abs continuous_fst
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun r=>isClosed_iInter fun _=>isClosed_iInter fun t=>isClosed_iInter fun _=>
      isClosed_le ((rootData_eval_continuous r).sub (rootData_eval_continuous t)).abs
        (continuous_snd.fst.mul continuous_const)

def rootDataBox : Set RootData :=
    Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ Set.pi univ (fun _ : ℝ=>Icc (-1:ℝ) 1))
def rootDataCompact (sum : Bool) (s : Finset ℝ) : Set RootData :=
    rootDataBox ∩ {q|LPFeasible sum s q.1 q.2.1 q.2.2}

theorem rootDataCompact_isCompact (sum : Bool) (s : Finset ℝ) :
    IsCompact (rootDataCompact sum s) := by
  have hBox : IsCompact rootDataBox :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_univ_pi fun _=>isCompact_Icc))
  exact hBox.inter_right (rootData_feasible_closed sum s)

theorem rootDataCompact_nonempty (sum : Bool) (s : Finset ℝ) :
    (rootDataCompact sum s).Nonempty := by
  refine ⟨(0,0,fun _=>0),?_,admissible_feasible sum s 0 0 _ (admissible_zero sum)⟩
  unfold rootDataBox
  simp [Pi.le_def]

theorem rootObjective_continuous (s : Finset ℝ) (c : ℝ→ℝ) (I : ℝ) :
    Continuous (fun q : RootData=>rootObjective s c I q.2.2 q.2.1) := by
  unfold rootObjective
  exact (continuous_finsetSum s fun r _=>continuous_const.mul (rootData_eval_continuous r)).add
    (continuous_snd.fst.mul continuous_const)

theorem rootData_restrict_values (sum : Bool) (s : Finset ℝ) (G L : ℝ) (v : ℝ→ℝ)
    (h : LPFeasible sum s G L v) :
    ∃ q∈rootDataCompact sum s,q.1=G ∧ q.2.1=L ∧ (∀ r∈s,q.2.2 r=v r) := by
  classical
  let w (x : ℝ) := if x∈s then v x else 0
  obtain ⟨⟨hG,hL,hG1,hL1,hGL⟩,hv,hsep⟩ := h
  have he : ∀ r∈s,w r=v r := by intro r hr; simp [w,hr]
  refine ⟨(G,L,w),?_,rfl,rfl,he⟩
  constructor
  · unfold rootDataBox
    refine ⟨⟨hG,hG1⟩,⟨hL,hL1⟩,?_⟩
    intro x _
    change -1≤w x ∧ w x≤1
    by_cases hx : x∈s
    · rw [he x hx]
      exact abs_le.mp ((hv x hx).trans hG1)
    · simp [w,hx]
  · refine ⟨⟨hG,hL,hG1,hL1,hGL⟩,?_,?_⟩
    · intro r hr
      simpa only [he r hr] using hv r hr
    · intro r hr t ht
      simpa only [he r hr,he t ht] using hsep r hr t ht

/-- The finite root LP supremum is an attained maximum under either
budget convention (no sign assumptions on the mass corrections). -/
theorem LPOptimal_attained (sum : Bool) (s : Finset ℝ) (c : ℝ→ℝ) (I : ℝ) :
    ∃ (G L : ℝ) (v : ℝ→ℝ), LPFeasible sum s G L v ∧
      rootObjective s c I v L=LPOptimal sum s c I := by
  obtain ⟨q,hq,hmax⟩ := (rootDataCompact_isCompact sum s).exists_isMaxOn
    (rootDataCompact_nonempty sum s) (rootObjective_continuous s c I).continuousOn
  refine ⟨q.1,q.2.1,q.2.2,hq.2,?_⟩
  have hu : ∀ z∈LPValues sum s c I,z≤rootObjective s c I q.2.2 q.2.1 := by
    intro z hz
    obtain ⟨G,L,v,h,rfl⟩ := hz
    obtain ⟨q',hq',_,hL,he⟩ := rootData_restrict_values sum s G L v h
    have hObj : rootObjective s c I q'.2.2 q'.2.1=rootObjective s c I v L := by
      unfold rootObjective
      rw [hL]
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      rw [he r hr]
    rw [←hObj]
    exact hmax hq'
  apply le_antisymm
  · exact le_csSup (LPValues_bdd sum s c I) ⟨_,_,_,hq.2,rfl⟩
  · exact csSup_le (LPValues_nonempty sum s c I) hu

#print axioms LPOptimal_attained
end SingleModeSuperquadratic
