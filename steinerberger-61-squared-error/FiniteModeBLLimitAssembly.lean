/- SPDX-License-Identifier: MIT -/
import FiniteModeCuspOptimization
set_option warningAsError true
noncomputable section
open Set Filter Finset
open scoped Topology BigOperators
namespace SingleModeSuperquadratic
open Stein61 Stein61Rate Stein61Fourier SineSquareTail

/-- Unified norm convention: sum=true is the sum budget; false is max. -/
def BLBudget (sum : Bool) (G L : ℝ) : Prop :=
    0≤G ∧ 0≤L ∧ G≤1 ∧ L≤1 ∧ (sum=true→G+L≤1)

def LPFeasible (sum : Bool) (s : Finset ℝ) (G L : ℝ) (v : ℝ→ℝ) : Prop :=
    BLBudget sum G L ∧ (∀ r∈s, |v r|≤G) ∧
      (∀ r∈s,∀ t∈s, |v r-v t|≤L*circleGap (r-t))

def BLAdmissible (sum : Bool) (G L : ℝ) (ψ : ℝ→ℝ) : Prop :=
    BLBudget sum G L ∧ Continuous ψ ∧ Function.Periodic ψ 1 ∧
      (∀ x, |ψ x|≤G) ∧ (∀ x y, |ψ x-ψ y|≤L*|x-y|)

def HasLocalCusps (s : Finset ℝ) (L : ℝ) (ψ : ℝ→ℝ) : Prop :=
    ∀ r∈s, ∀ᶠ x in 𝓝 r, ψ x=ψ r+L*|x-r|

def LPValues (sum : Bool) (s : Finset ℝ) (c : ℝ→ℝ) (I : ℝ) : Set ℝ :=
    {z|∃ (G L : ℝ) (v : ℝ→ℝ), LPFeasible sum s G L v ∧ z=rootObjective s c I v L}
def LPOptimal (sum : Bool) (s : Finset ℝ) (c : ℝ→ℝ) (I : ℝ) : ℝ := sSup (LPValues sum s c I)

def BLSequenceValues (sum : Bool) (T : ℕ→(ℝ→ℝ)→ℝ) (n : ℕ) : Set ℝ :=
    {z|∃ (G L : ℝ) (ψ : ℝ→ℝ), BLAdmissible sum G L ψ ∧ z=|T n ψ|}
def BLSequenceNorm (sum : Bool) (T : ℕ→(ℝ→ℝ)→ℝ) (n : ℕ) : ℝ := sSup (BLSequenceValues sum T n)

theorem admissible_feasible (sum : Bool) (s : Finset ℝ) (G L : ℝ) (ψ : ℝ→ℝ) (h : BLAdmissible sum G L ψ) :
    LPFeasible sum s G L ψ := by
  obtain ⟨hb,_,hper,hG,hL⟩ := h
  exact ⟨hb,fun r _=>hG r,fun r _ t _=>periodic_lip_circle ψ hper L hL r t⟩

theorem admissible_neg (sum : Bool) (G L : ℝ) (ψ : ℝ→ℝ) (h : BLAdmissible sum G L ψ) :
    BLAdmissible sum G L (fun x=> -ψ x) := by
  obtain ⟨hb,hc,hper,hG,hL⟩ := h
  refine ⟨hb,hc.neg,?_,?_,?_⟩
  · intro x
    change -ψ (x+1)= -ψ x
    rw [hper x]
  · intro x
    simpa using hG x
  · intro x y
    have he : -ψ x-(-ψ y)=-(ψ x-ψ y) := by ring
    simp_rw [he,abs_neg,hL x y]

theorem admissible_zero (sum : Bool) : BLAdmissible sum 0 0 (fun _=>0) := by
  refine ⟨?_,continuous_const,?_,?_,?_⟩
  · unfold BLBudget
    norm_num
  · intro x
    rfl
  · intro x
    norm_num
  · intro x y
    norm_num

theorem LPValues_nonempty (sum : Bool) (s : Finset ℝ) (c : ℝ→ℝ) (I : ℝ) : (LPValues sum s c I).Nonempty := by
  refine ⟨0,0,0,fun _=>0,admissible_feasible sum s 0 0 _ (admissible_zero sum),?_⟩
  unfold rootObjective
  simp

theorem LPValues_bdd (sum : Bool) (s : Finset ℝ) (c : ℝ→ℝ) (I : ℝ) : BddAbove (LPValues sum s c I) := by
  refine ⟨(∑ r∈s,|c r|)+|I|,?_⟩
  intro z hz
  obtain ⟨G,L,v,⟨⟨hG,hL,hG1,hL1,_⟩,hv,_⟩,rfl⟩ := hz
  unfold rootObjective
  apply add_le_add
  · apply Finset.sum_le_sum
    intro r hr
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ((hv r hr).trans hG1))
  · exact (le_abs_self _).trans (by rw [abs_mul,abs_of_nonneg hL]; exact mul_le_of_le_one_left (abs_nonneg _) hL1)

theorem actualBLValues_nonempty (sum : Bool) (T : ℕ→(ℝ→ℝ)→ℝ) (n : ℕ) : (BLSequenceValues sum T n).Nonempty :=
  ⟨_,0,0,fun _=>0,admissible_zero sum,rfl⟩

theorem rootObjective_approx_admissible (sum : Bool) (s : Finset ℝ) (hs : s.Nonempty) (c : ℝ→ℝ) (I : ℝ)
    (G L η : ℝ) (v : ℝ→ℝ) (hη : 0<η) (h : LPFeasible sum s G L v)
    (hRoots : ∀ r∈s,r∈Ico (0:ℝ) 1) :
    ∃ (G' L' : ℝ) (ψ : ℝ→ℝ), BLAdmissible sum G' L' ψ ∧
      HasLocalCusps s L' ψ ∧ |rootObjective s c I ψ L'-rootObjective s c I v L|<η := by
  obtain ⟨⟨hG,hL,hG1,hL1,hSum⟩,hv,hsep⟩ := h
  obtain ⟨ψ,G',L',hG',hL',hSum',hG1',hL1',hc,hper,hb,hLip,hCusp,hobj⟩ :=
    rootObjective_approx_by_cusps s hs c I v G L η hη hG hL hv hsep hRoots
  exact ⟨G',L',ψ,⟨⟨hG'.le,hL'.le,hG1' hG1,hL1' hL1,fun h=>hSum' (hSum h)⟩,hc,hper,hb,hLip⟩,hCusp,hobj⟩

/-- Uniform objective error from perturbing the finite mass coefficients and
total first absolute moment; actual analytic estimates supply these data. -/
theorem rootObjective_uniform_error (sum : Bool) (s : Finset ℝ) (c d : ℝ→ℝ) (I J : ℝ)
    (G L : ℝ) (v : ℝ→ℝ) (h : LPFeasible sum s G L v) :
    rootObjective s c I v L ≤ rootObjective s d J v L+
      ((∑ r∈s,|c r-d r|)+|I-J|) := by
  obtain ⟨⟨hG,hL,hG1,hL1,_⟩,hv,_⟩ := h
  unfold rootObjective
  have h1 : (∑ r∈s,c r*v r)≤(∑ r∈s,d r*v r)+(∑ r∈s,|c r-d r|) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r hr
    have h' : (c r-d r)*v r≤|c r-d r| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ((hv r hr).trans hG1))
    nlinarith
  have h2 : L*I≤L*J+|I-J| := by
    have h' : L*(I-J)≤|I-J| := (le_abs_self _).trans (by rw [abs_mul,abs_of_nonneg hL]; exact mul_le_of_le_one_left (abs_nonneg _) hL1)
    nlinarith
  linarith

/-- Conditional exact finite mixed-mode BL limit. T is the *already n-scaled*
signed discrepancy. Upper decomposition and cusp-test convergence are the
two remaining analytic inputs; this theorem supplies the complete finite
dimensional optimization and limit argument for either norm convention. -/
theorem finiteMode_BL_limit_of_uniform_and_cusp (sum : Bool) (s : Finset ℝ) (hs : s.Nonempty)
    (hRoots : ∀ r∈s,r∈Ico (0:ℝ) 1) (c : ℝ→ℝ) (I : ℝ)
    (T : ℕ→(ℝ→ℝ)→ℝ) (e : ℕ→ℝ)
    (hOdd : ∀ n ψ, T n (fun x=> -ψ x)= -T n ψ)
    (hErr : Tendsto e atTop (𝓝 0))
    (hUpper : ∀ n G L ψ, BLAdmissible sum G L ψ→T n ψ≤rootObjective s c I ψ L+e n)
    (hCusp : ∀ G L ψ, BLAdmissible sum G L ψ→HasLocalCusps s L ψ→
      Tendsto (fun n=>T n ψ) atTop (𝓝 (rootObjective s c I ψ L))) :
    Tendsto (BLSequenceNorm sum T) atTop (𝓝 (LPOptimal sum s c I)) := by
  have hLP := LPValues_bdd sum s c I
  have hLPnon := LPValues_nonempty sum s c I
  have hU : ∀ n z, z∈BLSequenceValues sum T n→z≤LPOptimal sum s c I+e n := by
    intro n z hz
    obtain ⟨G,L,ψ,hA,rfl⟩ := hz
    have h1 : rootObjective s c I ψ L≤LPOptimal sum s c I :=
      le_csSup hLP ⟨G,L,ψ,admissible_feasible sum s G L ψ hA,rfl⟩
    have hNeg := admissible_neg sum G L ψ hA
    have h2 : rootObjective s c I (fun x=> -ψ x) L≤LPOptimal sum s c I :=
      le_csSup hLP ⟨G,L,_,admissible_feasible sum s G L _ hNeg,rfl⟩
    rw [abs_le]
    have hpos := hUpper n G L ψ hA
    have hn := hUpper n G L _ hNeg
    rw [hOdd] at hn
    constructor <;> linarith
  have hBdd (n : ℕ) : BddAbove (BLSequenceValues sum T n) :=
    ⟨_,fun z hz=>hU n z hz⟩
  have hD (n : ℕ) : BLSequenceNorm sum T n≤LPOptimal sum s c I+e n :=
    csSup_le (actualBLValues_nonempty sum T n) (fun z hz=>hU n z hz)
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨z,hz,hzx⟩ : ∃ z∈LPValues sum s c I,x<z := by
      by_contra! h
      exact (not_lt_of_ge (csSup_le hLPnon h)) hx
    obtain ⟨G,L,v,hF,rfl⟩ := hz
    let η := (rootObjective s c I v L-x)/2
    have hη : 0<η := by unfold η; linarith
    obtain ⟨G',L',ψ,hA,hLocal,hObj⟩ := rootObjective_approx_admissible sum s hs c I G L η v hη hF hRoots
    have hxx : x<rootObjective s c I ψ L' := by
      have hh := (abs_lt.mp hObj).1
      unfold η at hh
      linarith
    filter_upwards [(tendsto_order.1 (hCusp G' L' ψ hA hLocal)).1 x hxx] with n hn
    refine hn.trans_le ((le_abs_self _).trans ?_)
    exact le_csSup (hBdd n) ⟨G',L',ψ,hA,rfl⟩
  · intro x hx
    have h := hErr.const_add (LPOptimal sum s c I)
    rw [add_zero] at h
    filter_upwards [(tendsto_order.1 h).2 x hx] with n hn
    exact (hD n).trans_lt hn

#print axioms finiteMode_BL_limit_of_uniform_and_cusp
end SingleModeSuperquadratic
