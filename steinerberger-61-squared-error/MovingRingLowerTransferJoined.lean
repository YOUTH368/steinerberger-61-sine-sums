/- SPDX-License-Identifier: MIT -/
import MovingRingCoreJoined
set_option warningAsError true
noncomputable section
open Stein61 Stein61Rate Stein61Fourier
namespace SineMovingRing

/-- A target whose small moving-ring test value is O(a²) cannot converge
to the actual centered-sine finite density faster than 1/n in BL. -/
theorem movingRing_lower_of_target_quadratic (p : ℝ) (hp : 1<p)
    (A : ℝ→ℝ) (C : ℝ) (hA : ∀ a>0,A a≤a^2*C) :
    ∃ b c : ℝ, 0<b ∧ b≤1 ∧ 0<c ∧ ∃ N : ℕ, ∀ n≥N,
      c/(n:ℝ)≤ (n:ℝ)*(∫ x in (0:ℝ)..1,
        movingRing (b/n) x*|centeredSine n x-rateLimit x|^p)-A (b/n) := by
  obtain ⟨b,hb,hb1,hD⟩ := movingRing_density_lower p hp
  obtain ⟨N,hN⟩ := exists_nat_ge (max 2 (32*C))
  refine ⟨b,b^2/32,hb,hb1,by positivity,N,?_⟩
  intro n hn
  have hnR : (N:ℝ)≤n := by exact_mod_cast hn
  have h2 : (2:ℝ)≤n := (le_max_left _ _).trans (hN.trans hnR)
  have h2n : 2≤n := by exact_mod_cast h2
  have h32 : 32*C≤(n:ℝ) := (le_max_right _ _).trans (hN.trans hnR)
  have hn0 : 0<(n:ℝ) := by positivity
  have hd := hD n h2n
  have ha := hA (b/n) (by positivity)
  have hsmall : (b/(n:ℝ))^2*C≤b^2/(32*(n:ℝ)) := by
    have hh : C/(n:ℝ)≤1/32 := (div_le_iff₀ hn0).2 (by linarith)
    calc
      _=(b^2/(n:ℝ))*(C/(n:ℝ)) := by field_simp
      _≤(b^2/(n:ℝ))*(1/32) := mul_le_mul_of_nonneg_left hh (by positivity)
      _=_ := by ring
  have he : (b^2/32)/(n:ℝ)=b^2/(32*(n:ℝ)) := by ring
  rw [he]
  have hh : b^2/(16*(n:ℝ))=2*(b^2/(32*(n:ℝ))) := by ring
  rw [hh] at hd
  linarith [ha.trans hsmall]
  
#print axioms movingRing_lower_of_target_quadratic
end SineMovingRing
