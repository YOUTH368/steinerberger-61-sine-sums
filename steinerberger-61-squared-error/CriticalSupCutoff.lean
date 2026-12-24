/- SPDX-License-Identifier: MIT -/
import CriticalActualCutoffIdentity
set_option warningAsError true
noncomputable section
open Filter Set
open scoped Topology
namespace CriticalOriginalConstant
open SineSquareTail Stein61 Stein61Rate Stein61Fourier

/-- Supremum of absolute tested errors is stable under uniform error. -/
theorem sup_abs_test_diff {α : Type*} (S : Set α) (hS : S.Nonempty)
    (f g : α→ℝ) (η : ℝ)
    (hf : BddAbove ((fun x=>|f x|) '' S))
    (hg : BddAbove ((fun x=>|g x|) '' S))
    (h : ∀ x∈S,|f x-g x|≤η) :
    |sSup ((fun x=>|f x|) '' S)-sSup ((fun x=>|g x|) '' S)|≤η := by
  rw [abs_le]
  constructor
  · have he : sSup ((fun x=>|g x|) '' S)≤sSup ((fun x=>|f x|) '' S)+η := by
      refine csSup_le (hS.image _) ?_
      rintro _ ⟨x,hx,rfl⟩
      have hf' := le_csSup hf (mem_image_of_mem _ hx)
      have hh := (abs_sub_comm (f x) (g x)).symm ▸ h x hx
      calc
        |g x| = |(g x-f x)+f x| := by ring_nf
        _ ≤ |g x-f x|+|f x| := abs_add_le _ _
        _ ≤ _ := by linarith
    linarith
  · have he : sSup ((fun x=>|f x|) '' S)≤sSup ((fun x=>|g x|) '' S)+η := by
      refine csSup_le (hS.image _) ?_
      rintro _ ⟨x,hx,rfl⟩
      have hg' := le_csSup hg (mem_image_of_mem _ hx)
      have hh := h x hx
      calc
        |f x| = |(f x-g x)+g x| := by ring_nf
        _ ≤ |f x-g x|+|g x| := abs_add_le _ _
        _ ≤ _ := by linarith
    linarith

def critMaxTests : Set (ℝ→ℝ) :=
  {ψ | Measurable ψ ∧ Function.Periodic ψ 1 ∧ (∀ x,|ψ x|≤1) ∧ (∀ x y,|ψ x-ψ y|≤|x-y|)}

def critSumTests : Set (ℝ→ℝ) :=
  {ψ | Measurable ψ ∧ Function.Periodic ψ 1 ∧
    ∃ G L : ℝ, 0≤G ∧ 0≤L ∧ G+L≤1 ∧ (∀ x,|ψ x|≤G) ∧ (∀ x y,|ψ x-ψ y|≤L*|x-y|)}

theorem critSum_subset_max : critSumTests⊆critMaxTests := by
  intro ψ hψ
  obtain ⟨hm,hp,G,L,hG,hL,hGL,hb,hlip⟩ := hψ
  refine ⟨hm,hp,fun x=>(hb x).trans (by linarith),fun x y=>(hlip x y).trans ?_⟩
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

theorem critMax_nonempty : critMaxTests.Nonempty := by
  refine ⟨fun _=>0,measurable_const,fun _=>rfl,fun _=>by norm_num,fun _ _=>by simp⟩

theorem critSum_nonempty : critSumTests.Nonempty := by
  refine ⟨fun _=>0,measurable_const,fun _=>rfl,0,0,by norm_num,by norm_num,by norm_num,
    fun _=>by norm_num,fun _ _=>by norm_num⟩

def criticalActualScaledTest (n : ℕ) (ψ : ℝ→ℝ) : ℝ :=
  ((n:ℝ)/Real.log n)*
      ((n:ℝ)*(∫ x in (0:ℝ)..1,(centeredSine n x-rateLimit x)^2*ψ x)-squareGridEval coeff ψ)

def criticalActualPrefixTest (n M : ℕ) (ψ : ℝ→ℝ) : ℝ :=
  ∑ z ∈ (Finset.range M).product (Finset.range M),critScaledPair n ψ z

def critActualBL (T : Set (ℝ→ℝ)) (n : ℕ) : ℝ :=
  sSup ((fun ψ=>|criticalActualScaledTest n ψ|) '' T)

def critPrefixBL (T : Set (ℝ→ℝ)) (n M : ℕ) : ℝ :=
  sSup ((fun ψ=>|criticalActualPrefixTest n M ψ|) '' T)

theorem critPrefix_bddAbove (T : Set (ℝ→ℝ)) (hT : T⊆critMaxTests) (n M : ℕ) (hn : 2≤n) :
    BddAbove ((fun ψ=>|criticalActualPrefixTest n M ψ|) '' T) := by
  refine ⟨∑ z∈(Finset.range M).product (Finset.range M),critWeight z,?_⟩
  rintro _ ⟨ψ,hψ,rfl⟩
  obtain ⟨hm,hp,hb,hL⟩ := hT hψ
  unfold criticalActualPrefixTest
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun z _=>critScaledPair_bound n hn ψ hm hp hb hL z))

theorem critActual_bddAbove (T : Set (ℝ→ℝ)) (hT : T⊆critMaxTests) (n : ℕ) (hn : 2≤n) :
    BddAbove ((fun ψ=>|criticalActualScaledTest n ψ|) '' T) := by
  refine ⟨∑' z,critWeight z,?_⟩
  rintro _ ⟨ψ,hψ,rfl⟩
  obtain ⟨hm,hp,hb,hL⟩ := hT hψ
  have hcut := critical_actual_test_cutoff n 0 hn ψ hm hp hb hL
  simpa [criticalActualScaledTest,pairTail] using hcut

/-- Actual full scaled periodic BL discrepancy uniformly approximated
by the finite pair-rectangle tested discrepancy's supremum, for either
sum or max budget. -/
theorem actual_critical_BL_cutoff (T : Set (ℝ→ℝ)) (hT : T⊆critMaxTests) (hT0 : T.Nonempty)
    (n M : ℕ) (hn : 2≤n) :
    |critActualBL T n-critPrefixBL T n M|≤∑' z,pairTail critWeight M z := by
  exact sup_abs_test_diff T hT0 _ _ _
    (critActual_bddAbove T hT n hn) (critPrefix_bddAbove T hT n M hn) (fun ψ hψ=>by
      obtain ⟨hm,hp,hb,hL⟩ := hT hψ
      exact critical_actual_test_cutoff n M hn ψ hm hp hb hL)

theorem actual_critical_BL_cutoff_sum (n M : ℕ) (hn : 2≤n) :
    |critActualBL critSumTests n-critPrefixBL critSumTests n M|≤∑' z,pairTail critWeight M z :=
  actual_critical_BL_cutoff critSumTests critSum_subset_max critSum_nonempty n M hn

theorem actual_critical_BL_cutoff_max (n M : ℕ) (hn : 2≤n) :
    |critActualBL critMaxTests n-critPrefixBL critMaxTests n M|≤∑' z,pairTail critWeight M z :=
  actual_critical_BL_cutoff critMaxTests (fun _ h=>h) critMax_nonempty n M hn

#print axioms sup_abs_test_diff
#print axioms actual_critical_BL_cutoff_sum
#print axioms actual_critical_BL_cutoff_max
end CriticalOriginalConstant
