/- SPDX-License-Identifier: MIT -/
import SharpCommonCellOffdiagJoined
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail SineGeneralP

theorem pair_test_reflect_integral (ψ : ℝ→ℝ) (n a b : ℕ) (u v : ℝ) :
    (∫ x in u..v, ψ (1-x)*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x))=
      ∫ x in (1-v)..(1-u), ψ x*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x) := by
  let F := fun x : ℝ=>ψ x*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x)
  have he (m : ℕ) (x : ℝ) : cosTailError n ((m:ℝ)*(1-x))=cosTailError n ((m:ℝ)*x) := by
    rw [show (m:ℝ)*(1-x)= -((m:ℝ)*x)+(m:ℤ) by push_cast; ring,
      cosTailError_add_int,cosTailError_neg]
  have hF (x : ℝ) : F (1-x)=ψ (1-x)*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x) := by
    dsimp [F]
    rw [he,he]
  simp_rw [← hF]
  exact intervalIntegral.integral_comp_sub_left (f:=F) 1

theorem reflected_test_lipschitz (ψ : ℝ→ℝ) (L : NNReal) (hψ : LipschitzWith L ψ) :
    LipschitzWith L (fun x : ℝ=>ψ (1-x)) := by
  intro x y
  have h := hψ (1-x) (1-y)
  have he : edist (1-x : ℝ) (1-y) = edist x y := by
    rw [edist_dist,edist_dist,Real.dist_eq,Real.dist_eq,show 1-x-(1-y)= -(x-y) by ring,abs_neg]
  rwa [he] at h

#print axioms pair_test_reflect_integral
#print axioms reflected_test_lipschitz
end SineSharpLower
