/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
set_option warningAsError true
noncomputable section
open Finset
namespace SuperquadraticMixing

/-- Algebraic collapse of asymmetric double sum into two one-mode moments. -/
theorem pairMomentAlgebra {ι : Type*} (M : Finset ι)
    (w l r : ι→ℝ) (hw : ∀ a∈M,0≤w a) (hl : ∀ a∈M,0≤l a)
    (hr : ∀ a∈M,0≤r a)
    (hA : ∑ a∈M,w a≤1)
    (L R : ℝ) (hL : ∑ a∈M,w a*l a≤L)
    (hR : ∑ a∈M,w a*r a≤R) :
    (∑ a∈M,∑ b∈M,w a*w b*(2*l a+4*r b))≤2*L+4*R := by
  let A := ∑ a∈M,w a
  let L₀ := ∑ a∈M,w a*l a
  let R₀ := ∑ a∈M,w a*r a
  have hA0 : 0≤A := Finset.sum_nonneg hw
  have hL0 : 0≤L₀ := Finset.sum_nonneg fun a ha=>mul_nonneg (hw a ha) (hl a ha)
  have hR0 : 0≤R₀ := Finset.sum_nonneg fun a ha=>mul_nonneg (hw a ha) (hr a ha)
  have he : (∑ a∈M,∑ b∈M,w a*w b*(2*l a+4*r b)) = 2*L₀*A+4*A*R₀ := by
    calc
      _ = ∑ a∈M,(2*(w a*l a)*A+4*w a*R₀) := by
        apply Finset.sum_congr rfl
        intro a _
        unfold A R₀
        rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · unfold L₀
          rw [←Finset.sum_mul,←Finset.mul_sum]
        · unfold A
          rw [←Finset.sum_mul,←Finset.mul_sum]
  rw [he]
  have h1 := mul_le_mul hL hA hA0 (hL0.trans hL)
  have h2 := mul_le_mul hA hR hR0 (by norm_num : 0≤(1:ℝ))
  nlinarith

#print axioms pairMomentAlgebra
end SuperquadraticMixing
