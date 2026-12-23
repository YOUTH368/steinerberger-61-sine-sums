/- SPDX-License-Identifier: MIT -/
import SharpTentRingGroupLower
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory intervalIntegral Filter
open scoped Topology
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail

/-- Positive explicit constant for the lower contribution of the
actual finite zero-root group, uniform in all positive prefix sizes. -/
def tentRingLowerConstant (p : ℝ) : ℝ := (coeff 0/200)^p/(6400*Real.pi)

theorem tentRingLowerConstant_pos (p : ℝ) : 0<tentRingLowerConstant p := by
  unfold tentRingLowerConstant coeff
  norm_num
  positivity

theorem tentRing_zeroGroup_scaled_lower (n M : ℕ) (hn : 2≤n) (hM : 0<M)
    (p : ℝ) (hp : 1<p) (α : ℝ) (hα : 0<α) (hα1 : α≤1)
    (hnlarge : 40/α≤(n:ℝ)) :
    tentRingLowerConstant p * α^(2-p) * (n:ℝ)^(1-p) ≤
      (n:ℝ)*(∫ x in (0:ℝ)..1,tentRing α x*|zeroGroupPrefix n M x|^p) := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp0 : 0≤p := by linarith
  have hαn : 40≤(n:ℝ)*α := (div_le_iff₀ hα).mp hnlarge
  have hsmall : abelW (n+1)≤α/40 := by
    unfold abelW
    push_cast
    apply (div_le_iff₀ (by positivity : 0<(n:ℝ)+1+1)).2
    nlinarith [hαn]
  have hlen : 4*Real.pi/((2*(n:ℝ)+1)*Real.pi)≤α/4 := by
    apply (div_le_iff₀ (by positivity : 0<(2*(n:ℝ)+1)*Real.pi)).2
    have h : (4:ℝ)≤α/4*(2*(n:ℝ)+1) := by nlinarith [hαn]
    nlinarith [mul_le_mul_of_nonneg_right h Real.pi_pos.le]
  have hw : (1:ℝ)/(2*(n:ℝ))≤abelW n := by
    unfold abelW
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast (show n+1≤2*n by omega))
  have hc : 0≤coeff 0 := coeff_nonneg_zeroGroup 0
  have hbase : (coeff 0/200)/(α*(n:ℝ))≤(1/200)*coeff 0*abelW n/(α/2) := by
    calc
      _ = ((1/200)*coeff 0*(1/(2*(n:ℝ))))/(α/2) := by field_simp
      _ ≤ _ := by gcongr
  have hpw := Real.rpow_le_rpow (by positivity : 0≤(coeff 0/200)/(α*(n:ℝ))) hbase hp0
  have h := tentRing_zeroGroup_lower n M hn hM p hp α hα hα1 hsmall hlen
  have h₁ : ((α/4)*(((coeff 0/200)/(α*(n:ℝ)))^p))*(α/4)/(400*Real.pi)≤
      ∫ x in (0:ℝ)..1,tentRing α x*|zeroGroupPrefix n M x|^p := by
    apply le_trans _ h
    gcongr
  have heq : tentRingLowerConstant p * α^(2-p) * (n:ℝ)^(1-p) =
      (n:ℝ)*(((α/4)*(((coeff 0/200)/(α*(n:ℝ)))^p))*(α/4)/(400*Real.pi)) := by
    unfold tentRingLowerConstant
    rw [Real.rpow_sub hα,Real.rpow_sub hnR,Real.rpow_one,Real.rpow_two,
      Real.div_rpow (by positivity : 0≤coeff 0/200) (by positivity : 0≤α*(n:ℝ)),
      Real.mul_rpow hα.le hnR.le]
    field_simp [Real.pi_ne_zero,(Real.rpow_pos_of_pos hα p).ne',(Real.rpow_pos_of_pos hnR p).ne']
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left h₁ hnR.le
#print axioms tentRing_zeroGroup_scaled_lower
end SineSharpLower
