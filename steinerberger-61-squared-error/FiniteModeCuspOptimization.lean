/- SPDX-License-Identifier: MIT -/
import FiniteModeCircleExtension
set_option warningAsError true
noncomputable section
open Set Filter Finset
open scoped Topology BigOperators
namespace SingleModeSuperquadratic
open Stein61 Stein61Rate Stein61Fourier SineSquareTail

theorem circleGap_pos_on_unique_roots (r t : ℝ) (hr : r∈Ico (0:ℝ) 1) (ht : t∈Ico (0:ℝ) 1) (hne : r≠t) :
    0<circleGap (r-t) := by
  have hn := (circleGap_bounds (r-t)).1
  by_contra! h
  have hz : circleGap (r-t)=0 := le_antisymm h hn
  obtain ⟨k,hK⟩ := circleGap_nearest_int (r-t)
  rw [hz,eq_comm,abs_eq_zero] at hK
  have hk : (k:ℝ)=r-t := by linarith
  have h1 : (-1:ℝ)<(k:ℝ) := by rw [hk]; linarith [hr.1,ht.2]
  have h2 : (k:ℝ)<1 := by rw [hk]; linarith [hr.2,ht.1]
  have h1' : (-1:ℤ)<k := by exact_mod_cast h1
  have h2' : k<1 := by exact_mod_cast h2
  have hk0 : k=0 := by omega
  rw [hk0,Int.cast_zero] at hk
  exact hne (by linarith)

def strictG (κ G : ℝ) : ℝ := κ*G+(1-κ)/2
def strictL (κ L : ℝ) : ℝ := κ*L+(1-κ)/2
def strictV (κ : ℝ) (v : ℝ→ℝ) (r : ℝ) : ℝ := κ*v r

theorem strictified_budgets (κ G L : ℝ) (hκ : 0<κ) (hκ1 : κ<1) (hG : 0≤G) (hL : 0≤L) :
    0<strictG κ G ∧ 0<strictL κ L ∧
      (G+L≤1→strictG κ G+strictL κ L≤1) ∧
      (G≤1→strictG κ G≤1) ∧ (L≤1→strictL κ L≤1) := by
  unfold strictG strictL
  have hκ0 : 0<1-κ := by linarith
  refine ⟨by positivity,by positivity,?_,?_,?_⟩
  · intro h
    have hh := mul_le_mul_of_nonneg_left h hκ.le
    linarith
  · intro h
    have hh := mul_le_mul_of_nonneg_left h hκ.le
    linarith
  · intro h
    have hh := mul_le_mul_of_nonneg_left h hκ.le
    linarith

/-- Interior approximation maintains either unit budget and gives the exact
positive local cusp at all roots simultaneously. -/
theorem strictified_cusp_extension (s : Finset ℝ) (hs : s.Nonempty) (v : ℝ→ℝ) (G L κ : ℝ)
    (hκ : 0<κ) (hκ1 : κ<1) (hG : 0≤G) (hL : 0≤L)
    (hv : ∀ r∈s, |v r|≤G)
    (hsep : ∀ r∈s,∀ t∈s, |v r-v t|≤L*circleGap (r-t))
    (hRoots : ∀ r∈s, r∈Ico (0:ℝ) 1) :
    ∃ ψ : ℝ→ℝ, Continuous ψ ∧ Function.Periodic ψ 1 ∧
      (∀ x, |ψ x|≤strictG κ G) ∧
      (∀ x y, |ψ x-ψ y|≤strictL κ L*|x-y|) ∧
      (∀ r∈s,ψ r=strictV κ v r) ∧
      (∀ r∈s, ∀ᶠ x in 𝓝 r,ψ x=strictV κ v r+strictL κ L*|x-r|) := by
  obtain ⟨hG',hL',_,_,_⟩ := strictified_budgets κ G L hκ hκ1 hG hL
  have hv' : ∀ r∈s, |strictV κ v r|≤strictG κ G := by
    intro r hr
    unfold strictV strictG
    rw [abs_mul,abs_of_pos hκ]
    have hh := mul_le_mul_of_nonneg_left (hv r hr) hκ.le
    linarith
  have hsep' : ∀ r∈s,∀ t∈s, |strictV κ v r-strictV κ v t|≤strictL κ L*circleGap (r-t) := by
    intro r hr t ht
    unfold strictV strictL
    rw [←mul_sub,abs_mul,abs_of_pos hκ,add_mul]
    have hh := mul_le_mul_of_nonneg_left (hsep r hr t ht) hκ.le
    rw [←mul_assoc] at hh
    linarith [mul_nonneg (show 0≤(1-κ)/2 by linarith) (circleGap_bounds (r-t)).1]
  let ψ := clippedEnvelope s hs (strictV κ v) (strictG κ G) (strictL κ L)
  refine ⟨ψ,clippedEnvelope_continuous s hs _ _ _ hL'.le,clippedEnvelope_periodic s hs _ _ _,
    clippedEnvelope_bound s hs _ _ _ hG'.le,clippedEnvelope_lip s hs _ _ _ hL'.le,
    clippedEnvelope_interpolates s hs _ _ _ hv' hsep',?_⟩
  intro r hr
  apply clippedEnvelope_local_cusp s hs _ _ _ hL'.le r hr (abs_le.mp (hv' r hr)).1
  · unfold strictV strictG
    have hh := mul_le_mul_of_nonneg_left (abs_le.mp (hv r hr)).2 hκ.le
    linarith
  · intro t ht hne
    unfold strictV circleCone strictL
    have hh := mul_le_mul_of_nonneg_left (abs_le.mp (hsep r hr t ht)).2 hκ.le
    have hd := circleGap_pos_on_unique_roots r t (hRoots r hr) (hRoots t ht) (Ne.symm hne)
    have hpos := mul_pos (show 0<(1-κ)/2 by linarith) hd
    nlinarith

/-- Directional BL limiting objective once analytic cell masses and moments
are supplied. No analytic assumptions are asserted by this definition. -/
def rootObjective (s : Finset ℝ) (c : ℝ→ℝ) (I : ℝ) (v : ℝ→ℝ) (L : ℝ) : ℝ :=
    (∑ r∈s, c r*v r)+L*I

theorem strictified_objective_eq (s : Finset ℝ) (c : ℝ→ℝ) (I : ℝ) (v : ℝ→ℝ) (L κ : ℝ) :
    rootObjective s c I (strictV κ v) (strictL κ L) =
      κ*rootObjective s c I v L+(1-κ)*(I/2) := by
  unfold rootObjective strictV strictL
  have he (r : ℝ) : c r*(κ*v r)=κ*(c r*v r) := by ring
  simp_rw [he,←Finset.mul_sum]
  ring

theorem strictified_objective_tendsto (s : Finset ℝ) (c : ℝ→ℝ) (I : ℝ) (v : ℝ→ℝ) (L : ℝ) :
    Tendsto (fun κ=>rootObjective s c I (strictV κ v) (strictL κ L)) (𝓝[<] (1:ℝ))
      (𝓝 (rootObjective s c I v L)) := by
  simp_rw [strictified_objective_eq]
  have h : Continuous (fun κ : ℝ=>κ*rootObjective s c I v L+(1-κ)*(I/2)) := by fun_prop
  have h' := h.continuousAt (x:=(1:ℝ))
  simpa [ContinuousWithinAt] using h'.continuousWithinAt (s:=Iio (1:ℝ))

/-- There is no loss in the finite-dimensional optimization if the lower
bound uses strictly feasible root data and actual periodic functions with
positive local cusps. Both norm conventions are preserved. -/
theorem rootObjective_approx_by_cusps (s : Finset ℝ) (hs : s.Nonempty) (c : ℝ→ℝ) (I : ℝ)
    (v : ℝ→ℝ) (G L η : ℝ) (hη : 0<η) (hG : 0≤G) (hL : 0≤L)
    (hv : ∀ r∈s, |v r|≤G)
    (hsep : ∀ r∈s,∀ t∈s, |v r-v t|≤L*circleGap (r-t))
    (hRoots : ∀ r∈s, r∈Ico (0:ℝ) 1) :
    ∃ (ψ : ℝ→ℝ) (G' L' : ℝ), 0<G' ∧ 0<L' ∧
      (G+L≤1→G'+L'≤1) ∧ (G≤1→G'≤1) ∧ (L≤1→L'≤1) ∧
      Continuous ψ ∧ Function.Periodic ψ 1 ∧ (∀ x, |ψ x|≤G') ∧
      (∀ x y, |ψ x-ψ y|≤L'*|x-y|) ∧
      (∀ r∈s, ∀ᶠ x in 𝓝 r, ψ x=ψ r+L'*|x-r|) ∧
      |rootObjective s c I ψ L'-rootObjective s c I v L|<η := by
  let δ := min (1/2:ℝ) (η/(2*(|I/2-rootObjective s c I v L|+1)))
  let κ := 1-δ
  have hδ : 0<δ := by unfold δ; positivity
  have hδ1 : δ≤1/2 := min_le_left _ _
  have hκ : 0<κ := by unfold κ; linarith
  have hκ1 : κ<1 := by unfold κ; linarith
  obtain ⟨hG',hL',hSum,hMaxG,hMaxL⟩ := strictified_budgets κ G L hκ hκ1 hG hL
  obtain ⟨ψ,hc,hper,hb,hLip,he,hcusp⟩ := strictified_cusp_extension s hs v G L κ hκ hκ1 hG hL hv hsep hRoots
  refine ⟨ψ,strictG κ G,strictL κ L,hG',hL',hSum,hMaxG,hMaxL,hc,hper,hb,hLip,?_,?_⟩
  · intro r hr
    rw [he r hr]
    exact hcusp r hr
  · have hobj : rootObjective s c I ψ (strictL κ L)=rootObjective s c I (strictV κ v) (strictL κ L) := by
      unfold rootObjective
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      rw [he r hr]
    rw [hobj,strictified_objective_eq]
    have hx : κ*rootObjective s c I v L+(1-κ)*(I/2)-rootObjective s c I v L=
      δ*(I/2-rootObjective s c I v L) := by unfold κ; ring
    rw [hx,abs_mul,abs_of_pos hδ]
    have hBound : δ≤η/(2*(|I/2-rootObjective s c I v L|+1)) := min_le_right _ _
    have hEq : η/(2*(|I/2-rootObjective s c I v L|+1))*(2*(|I/2-rootObjective s c I v L|+1))=η :=
      div_mul_cancel₀ _ (by positivity)
    have hLe := mul_le_mul_of_nonneg_right hBound (show 0≤2*(|I/2-rootObjective s c I v L|+1) by positivity)
    rw [hEq] at hLe
    nlinarith [mul_nonneg hδ.le (abs_nonneg (I/2-rootObjective s c I v L))]

#print axioms strictified_cusp_extension
#print axioms rootObjective_approx_by_cusps
end SingleModeSuperquadratic
