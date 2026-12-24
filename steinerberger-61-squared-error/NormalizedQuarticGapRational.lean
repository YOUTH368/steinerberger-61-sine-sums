/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
set_option warningAsError true
namespace NormalizedQuarticGap

noncomputable section

def Tbar : ℝ := (27/10)*(66/125)^3*(1/(7:ℝ)^6+1/(5*7^5))
def Bbar : ℝ := (27/10)*((137/1000)^3/2+2*(3/50)^3/3+
  (267/500)^3*(1/(4:ℝ)^6+1/(5*4^5)))
def Obar : ℝ := (13/2)*((137/1000)^4/2+2*(3/50)^4/3+
  (267/500)^4*(1/(4:ℝ)^8+1/(7*4^7)))
def Ebar : ℝ := (4/3)*Obar
def Mbar : ℝ := (13/2)*(100/157)^4+Obar
def L2 : ℝ := (3/22)^3*(14/33)*(1/10)
def L3 (J : ℝ) : ℝ := (2/3)*(157/2700)^3*(28/55)*J

/-- All rational deductions in the final gap. J=2/5 is the paper's stronger
integer certificate; J=1/3 is sufficient for qualitative nonconvergence. -/
def gap (J : ℝ) : ℝ := min (4*L3 J/3) (2*L2/3) - 2*Tbar - (2*Bbar+4*Tbar)*Ebar

theorem Tbar_nonneg : 0 ≤ Tbar := by norm_num [Tbar]
theorem Bbar_nonneg : 0 ≤ Bbar := by norm_num [Bbar]
theorem Ebar_nonneg : 0 ≤ Ebar := by norm_num [Ebar,Obar]
theorem Mbar_pos : 0 < Mbar := by norm_num [Mbar,Obar]

theorem gap_strong : Mbar/250000 < gap (2/5) := by
  norm_num [gap,Tbar,Bbar,Ebar,Obar,Mbar,L2,L3,min_def]

theorem gap_weak : 0 < gap (1/3) := by
  norm_num [gap,Tbar,Bbar,Ebar,Obar,L2,L3,min_def]

theorem gap_lower_of_bounds (B₂ B₃ T B e K₀ K₂ J : ℝ)
    (h₂ : L2 ≤ B₂) (h₃ : L3 J ≤ B₃)
    (hT0 : 0 ≤ T) (hT : T ≤ Tbar) (hB0 : 0 ≤ B) (hB : B ≤ Bbar)
    (he0 : 0 ≤ e) (he : e ≤ Ebar)
    (hcomparison : min (4*B₃/3) (2*B₂/3)-2*T-(2*B+4*T)*e ≤ K₀-K₂) :
    gap J ≤ K₀-K₂ := by
  unfold gap
  have hmin : min (4*L3 J/3) (2*L2/3) ≤ min (4*B₃/3) (2*B₂/3) :=
    min_le_min (by linarith) (by linarith)
  have hp : (2*B+4*T)*e ≤ (2*Bbar+4*Tbar)*Ebar :=
    mul_le_mul (by linarith) he he0 (by linarith [Bbar_nonneg,Tbar_nonneg])
  linarith

theorem normalized_gap_strong_of_bounds (B₂ B₃ T B e M K₀ K₂ : ℝ)
    (h₂ : L2 ≤ B₂) (h₃ : L3 (2/5) ≤ B₃)
    (hT0 : 0 ≤ T) (hT : T ≤ Tbar) (hB0 : 0 ≤ B) (hB : B ≤ Bbar)
    (he0 : 0 ≤ e) (he : e ≤ Ebar) (hM0 : 0 < M) (hM : M ≤ Mbar)
    (hcomparison : min (4*B₃/3) (2*B₂/3)-2*T-(2*B+4*T)*e ≤ K₀-K₂) :
    1/250000 < (K₀-K₂)/M := by
  apply (lt_div_iff₀ hM0).2
  have hg := gap_lower_of_bounds B₂ B₃ T B e K₀ K₂ (2/5) h₂ h₃ hT0 hT hB0 hB he0 he hcomparison
  linarith [gap_strong]

/-- Two possible explicit q2/q3 transport plans; their saving is uniform
without requiring B₂≥2B₃. This is the scalar transport comparison, not
yet a measure-theoretic KR norm identity. -/
def proxyCost (B₂ B₃ : ℝ) : ℝ :=
  if 2*B₃≤B₂ then B₂/2-2*B₃/3 else 2*B₃/3-B₂/6

theorem proxySaving (B₂ B₃ : ℝ) :
    B₂/2+2*B₃/3-proxyCost B₂ B₃ = min (4*B₃/3) (2*B₂/3) := by
  unfold proxyCost
  by_cases h : 2*B₃≤B₂
  · rw [if_pos h,min_eq_left (by linarith)]
    linarith
  · rw [if_neg h,min_eq_right (by linarith [lt_of_not_ge h])]
    linarith

#print axioms gap_strong
#print axioms gap_weak
#print axioms normalized_gap_strong_of_bounds
#print axioms proxySaving
end
end NormalizedQuarticGap
