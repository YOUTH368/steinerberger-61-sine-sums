/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticGapRational
set_option warningAsError true
noncomputable section
namespace NormalizedQuarticGap

/-- Excess correction magnitude on phase j=3: only q5 and q≥9 need penalties
over the phase-zero magnitude; q5 contributes one extra unit, tail six. -/
def X5bar : ℝ := 4*(27/10)*(267/500)^3/(5:ℝ)^7
def T9bar : ℝ := (27/10)*(66/125)^3*(1/(9:ℝ)^6+1/(5*9^5))
def X3bar : ℝ := X5bar+6*T9bar

def maxPhaseThreeMargin : ℝ :=
    min (4*((308:ℝ)/10000000)/3) (2*((560:ℝ)/1000000)/3) -
      X3bar/2 - (2*Bbar+X3bar)*Ebar

/-- Exact rational gap exceeds 1/100000 after normalization by Mbar. -/
theorem maxPhaseThreeMargin_gt : Mbar/100000 < maxPhaseThreeMargin := by
  norm_num [maxPhaseThreeMargin,X3bar,X5bar,T9bar,Bbar,Ebar,Obar,Mbar,min_def]

def maxPhaseThreeGap : ℝ := maxPhaseThreeMargin/Mbar

theorem maxPhaseThreeGap_gt : (1:ℝ)/100000 < maxPhaseThreeGap := by
  unfold maxPhaseThreeGap
  apply (lt_div_iff₀ Mbar_pos).2
  linarith [maxPhaseThreeMargin_gt]

/-- Pure scalar implication of the excess-weight proxy estimate. For
the true actual phase-three LP, the finite Fourier bounds supply the
inputs; this lemma does not itself assert the analytic phase identity. -/
theorem max_phase_three_gap_of_bounds (b c X A e M K₀ K₃ : ℝ)
    (hb:(560:ℝ)/1000000≤b) (hc:(308:ℝ)/10000000≤c)
    (hX0:0≤X) (hX:X≤X3bar) (hA0:0≤A) (hA:A≤Bbar)
    (he0:0≤e) (he:e≤Ebar) (hM:0<M) (hMbar:M≤Mbar)
    (hcomp:(min (4*c/3) (2*b/3)-X/2-(2*A+X)*e)/M≤K₀-K₃) :
    maxPhaseThreeGap≤K₀-K₃ := by
  have ht := (div_le_iff₀ hM).1 hcomp
  have hmin : min (4*((308:ℝ)/10000000)/3) (2*((560:ℝ)/1000000)/3) ≤
      min (4*c/3) (2*b/3) := min_le_min (by linarith) (by linarith)
  have hp : (2*A+X)*e≤(2*Bbar+X3bar)*Ebar := mul_le_mul
    (by linarith) he he0 (by linarith [Bbar_nonneg])
  have hm : maxPhaseThreeMargin≤(K₀-K₃)*M := by
    unfold maxPhaseThreeMargin
    linarith only [hmin,hX,hp,ht]
  have hPos : 0≤maxPhaseThreeMargin := by linarith [maxPhaseThreeMargin_gt,Mbar_pos]
  unfold maxPhaseThreeGap
  exact (div_le_div_of_nonneg_left hPos hM hMbar).trans ((div_le_iff₀ hM).2 hm)

#print axioms maxPhaseThreeMargin_gt
#print axioms maxPhaseThreeGap_gt
#print axioms max_phase_three_gap_of_bounds
end NormalizedQuarticGap
