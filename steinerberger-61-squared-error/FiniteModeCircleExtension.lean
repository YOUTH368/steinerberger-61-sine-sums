/- SPDX-License-Identifier: MIT -/
import OneModeFrequencyMaxBL
import Mathlib.Order.Filter.Finite
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology
namespace SingleModeSuperquadratic
open Stein61 Stein61Rate Stein61Fourier SineSquareTail

/-- A periodic Lipschitz function automatically obeys the circle metric
bound, even if its admissibility was stated with ordinary real distance. -/
theorem periodic_lip_circle (ψ : ℝ→ℝ) (hper : Function.Periodic ψ 1) (L : ℝ)
    (hLip : ∀ x y, |ψ x-ψ y|≤L*|x-y|) (x y : ℝ) :
    |ψ x-ψ y|≤L*circleGap (x-y) := by
  obtain ⟨k,hk⟩ := circleGap_nearest_int (x-y)
  have he : ψ (y+(k:ℝ))=ψ y := by simpa using (hper.int_mul k) y
  rw [hk]
  simpa only [he,sub_add_eq_sub_sub] using hLip x (y+(k:ℝ))

/-- Circle cones and their finite lower envelope. -/
def circleCone (v : ℝ→ℝ) (L r x : ℝ) : ℝ := v r+L*circleGap (x-r)
def coneEnvelope (s : Finset ℝ) (hs : s.Nonempty) (v : ℝ→ℝ) (L x : ℝ) : ℝ :=
  s.inf' hs (fun r=>circleCone v L r x)
def clippedEnvelope (s : Finset ℝ) (hs : s.Nonempty) (v : ℝ→ℝ) (G L x : ℝ) : ℝ :=
  min G (max (-G) (coneEnvelope s hs v L x))

theorem circleCone_periodic (v : ℝ→ℝ) (L r : ℝ) : Function.Periodic (circleCone v L r) 1 := by
  intro x
  unfold circleCone
  rw [show x+1-r=x-r+1 by ring,circleGap_periodic]

theorem circleCone_lip (v : ℝ→ℝ) (L r : ℝ) (hL : 0≤L) (x y : ℝ) :
    |circleCone v L r x-circleCone v L r y|≤L*|x-y| := by
  unfold circleCone
  rw [show v r+L*circleGap (x-r)-(v r+L*circleGap (y-r))=L*(circleGap (x-r)-circleGap (y-r)) by ring,
    abs_mul,abs_of_nonneg hL]
  exact mul_le_mul_of_nonneg_left (by simpa only [sub_sub_sub_cancel_right] using circleGap_lipschitz (x-r) (y-r)) hL

theorem circleCone_continuous (v : ℝ→ℝ) (L r : ℝ) : Continuous (circleCone v L r) := by
  have hLip : LipschitzWith 1 circleGap := LipschitzWith.of_dist_le_mul fun x y=>by simpa [Real.dist_eq] using circleGap_lipschitz x y
  exact continuous_const.add (continuous_const.mul (hLip.continuous.comp (by fun_prop)))

theorem coneEnvelope_periodic (s : Finset ℝ) (hs : s.Nonempty) (v : ℝ→ℝ) (L : ℝ) :
    Function.Periodic (coneEnvelope s hs v L) 1 := by
  intro x
  unfold coneEnvelope
  congr 1
  funext r
  exact circleCone_periodic v L r x

theorem coneEnvelope_lip (s : Finset ℝ) (hs : s.Nonempty) (v : ℝ→ℝ) (L : ℝ) (hL : 0≤L) (x y : ℝ) :
    |coneEnvelope s hs v L x-coneEnvelope s hs v L y|≤L*|x-y| := by
  obtain ⟨r,hr,he⟩ := Finset.exists_mem_eq_inf' hs (fun r=>circleCone v L r y)
  obtain ⟨t,ht,he'⟩ := Finset.exists_mem_eq_inf' hs (fun r=>circleCone v L r x)
  have h1 : coneEnvelope s hs v L x≤circleCone v L r x := Finset.inf'_le _ hr
  have h2 : coneEnvelope s hs v L y≤circleCone v L t y := Finset.inf'_le _ ht
  have h3 := (abs_le.mp (circleCone_lip v L r hL x y)).2
  have h4 := (abs_le.mp (circleCone_lip v L t hL x y)).1
  change coneEnvelope s hs v L y=circleCone v L r y at he
  change coneEnvelope s hs v L x=circleCone v L t x at he'
  rw [abs_le]
  constructor <;> linarith

theorem clippedEnvelope_periodic (s : Finset ℝ) (hs : s.Nonempty) (v : ℝ→ℝ) (G L : ℝ) :
    Function.Periodic (clippedEnvelope s hs v G L) 1 := by
  intro x
  unfold clippedEnvelope
  rw [coneEnvelope_periodic s hs v L x]

theorem clippedEnvelope_bound (s : Finset ℝ) (hs : s.Nonempty) (v : ℝ→ℝ) (G L : ℝ) (hG : 0≤G) (x : ℝ) :
    |clippedEnvelope s hs v G L x|≤G := by
  unfold clippedEnvelope
  rw [abs_le]
  exact ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩

theorem clippedEnvelope_lip (s : Finset ℝ) (hs : s.Nonempty) (v : ℝ→ℝ) (G L : ℝ) (hL : 0≤L) (x y : ℝ) :
    |clippedEnvelope s hs v G L x-clippedEnvelope s hs v G L y|≤L*|x-y| := by
  unfold clippedEnvelope
  have h := abs_min_sub_min_le_max G (max (-G) (coneEnvelope s hs v L x))
    G (max (-G) (coneEnvelope s hs v L y))
  have h' := abs_max_sub_max_le_max (-G) (coneEnvelope s hs v L x) (-G) (coneEnvelope s hs v L y)
  simp only [sub_self,abs_zero] at h h'
  rw [max_eq_right (abs_nonneg (max (-G) (coneEnvelope s hs v L x)-max (-G) (coneEnvelope s hs v L y)))] at h
  rw [max_eq_right (abs_nonneg (coneEnvelope s hs v L x-coneEnvelope s hs v L y))] at h'
  exact h.trans (h'.trans (coneEnvelope_lip s hs v L hL x y))

theorem clippedEnvelope_continuous (s : Finset ℝ) (hs : s.Nonempty) (v : ℝ→ℝ) (G L : ℝ) (hL : 0≤L) :
    Continuous (clippedEnvelope s hs v G L) := by
  have hLip : LipschitzWith ⟨L,hL⟩ (clippedEnvelope s hs v G L) :=
    LipschitzWith.of_dist_le_mul fun x y=>by
      change dist (clippedEnvelope s hs v G L x) (clippedEnvelope s hs v G L y) ≤ L * dist x y
      simpa [Real.dist_eq] using clippedEnvelope_lip s hs v G L hL x y
  exact hLip.continuous

/-- Every feasible set of root values extends to a genuine periodic test. -/
theorem clippedEnvelope_interpolates (s : Finset ℝ) (hs : s.Nonempty) (v : ℝ→ℝ) (G L : ℝ)
    (hv : ∀ r∈s, |v r|≤G) (hsep : ∀ r∈s,∀ t∈s, |v r-v t|≤L*circleGap (r-t))
    (r : ℝ) (hr : r∈s) : clippedEnvelope s hs v G L r=v r := by
  have he : coneEnvelope s hs v L r=v r := by
    unfold coneEnvelope
    apply le_antisymm
    · have h := Finset.inf'_le (fun t=>circleCone v L t r) hr
      unfold circleCone at h
      rw [sub_self,circleGap_eq_on_half (by norm_num) (by norm_num),mul_zero,add_zero] at h
      exact h
    · apply Finset.le_inf'
      intro t ht
      unfold circleCone
      have h := (abs_le.mp (hsep r hr t ht)).2
      linarith
  unfold clippedEnvelope
  rw [he,max_eq_right (abs_le.mp (hv r hr)).1,min_eq_right (abs_le.mp (hv r hr)).2]

theorem circleExtension_iff (s : Finset ℝ) (hs : s.Nonempty) (v : ℝ→ℝ) (G L : ℝ)
    (hG : 0≤G) (hL : 0≤L) :
    (∃ ψ : ℝ→ℝ, Continuous ψ ∧ Function.Periodic ψ 1 ∧ (∀ x, |ψ x|≤G) ∧
      (∀ x y, |ψ x-ψ y|≤L*|x-y|) ∧ (∀ r∈s,ψ r=v r)) ↔
    ((∀ r∈s, |v r|≤G) ∧ (∀ r∈s,∀ t∈s, |v r-v t|≤L*circleGap (r-t))) := by
  constructor
  · rintro ⟨ψ,_,hper,hb,hLip,he⟩
    refine ⟨?_,?_⟩
    · intro r hr
      rw [←he r hr]
      exact hb r
    · intro r hr t ht
      rw [←he r hr,←he t ht]
      exact periodic_lip_circle ψ hper L hLip r t
  · rintro ⟨hv,hsep⟩
    exact ⟨clippedEnvelope s hs v G L,clippedEnvelope_continuous s hs v G L hL,
      clippedEnvelope_periodic s hs v G L,clippedEnvelope_bound s hs v G L hG,
      clippedEnvelope_lip s hs v G L hL,clippedEnvelope_interpolates s hs v G L hv hsep⟩

/-- Strictly feasible data allow positive cusp slope L at every root
simultaneously, while respecting the same global periodic test budgets. -/
theorem clippedEnvelope_local_cusp (s : Finset ℝ) (hs : s.Nonempty) (v : ℝ→ℝ) (G L : ℝ)
    (hL : 0≤L) (r : ℝ) (hr : r∈s) (hLow : -G≤v r) (hUp : v r<G)
    (hStrict : ∀ t∈s,t≠r→v r<circleCone v L t r) :
    ∀ᶠ x in 𝓝 r, clippedEnvelope s hs v G L x=v r+L*|x-r| := by
  classical
  have hSelf : circleCone v L r r=v r := by
    unfold circleCone
    rw [sub_self,circleGap_eq_on_half (by norm_num) (by norm_num),mul_zero,add_zero]
  have hOther : ∀ᶠ x in 𝓝 r, ∀ t∈s, circleCone v L r x≤circleCone v L t x := by
    apply (Filter.eventually_all_finset s).2
    intro t ht
    by_cases he : t=r
    · subst t
      exact Eventually.of_forall fun _=>le_rfl
    · have h := hStrict t ht he
      rw [←hSelf] at h
      have hh : ContinuousAt (fun x=>circleCone v L t x-circleCone v L r x) r :=
        (circleCone_continuous v L t).continuousAt.sub (circleCone_continuous v L r).continuousAt
      have hpos : 0<circleCone v L t r-circleCone v L r r := sub_pos.mpr h
      filter_upwards [hh.eventually (Ioi_mem_nhds hpos)] with x hx
      exact sub_nonneg.mp hx.le
  have hU : ∀ᶠ x in 𝓝 r,circleCone v L r x<G := by
    have h : ContinuousAt (circleCone v L r) r := (circleCone_continuous v L r).continuousAt
    exact h.eventually (Iio_mem_nhds (show circleCone v L r r<G by rwa [hSelf]))
  have hNear : ∀ᶠ x in 𝓝 r, |x-r|≤1/2 := by
    have h : ContinuousAt (fun x : ℝ=>|x-r|) r := by fun_prop
    filter_upwards [h.eventually (Iio_mem_nhds (by norm_num : |r-r|<(1/2:ℝ)))] with x hx
    exact hx.le
  filter_upwards [hOther,hU,hNear] with x hdom hup hnear
  have he : coneEnvelope s hs v L x=circleCone v L r x := by
    exact le_antisymm (Finset.inf'_le _ hr) (Finset.le_inf' _ _ hdom)
  have hlow : -G≤circleCone v L r x := by
    unfold circleCone
    linarith [mul_nonneg hL (circleGap_bounds (x-r)).1]
  unfold clippedEnvelope circleCone at *
  rw [he,max_eq_right hlow,min_eq_right hup.le,gap_abs_half _ hnear]

#print axioms circleExtension_iff
#print axioms clippedEnvelope_local_cusp
end SingleModeSuperquadratic
