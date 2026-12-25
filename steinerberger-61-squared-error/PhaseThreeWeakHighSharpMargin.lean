/- SPDX-License-Identifier: MIT -/
import PhaseThreeWeakSharpMargin
set_option warningAsError true
noncomputable section
namespace NormalizedQuarticGap

/-- Refined excess majorant: exact q5 amplification ≤13/8, and q9–13
use q-7 rather than 7, with their exact Euler totients. q≥14 retains
the old universal amplification 7. -/
def X3highSharp : ℝ := (5/8)*X5bar+(27/10)*(66/125)^3*
  (6/(9:ℝ)^7+8/(10:ℝ)^7+30/(11:ℝ)^7+16/(12:ℝ)^7+60/(13:ℝ)^7+
    6*(1/(14:ℝ)^6+1/(5*(14:ℝ)^5)))
def phaseThreeWeakHighSharpMargin : ℝ :=
    min (4*L3 (1/3)/3) (2*L2/3)-X3highSharp/2-(2*Bbar+X3highSharp)*Ebar
def phaseThreeWeakHighSharpGap : ℝ := phaseThreeWeakHighSharpMargin/Mbar

theorem phaseThreeWeakHighSharpMargin_gt : (15/2000000)*Mbar<phaseThreeWeakHighSharpMargin := by
  norm_num [phaseThreeWeakHighSharpMargin,X3highSharp,X5bar,L2,L3,Bbar,Ebar,Obar,Mbar,min_def]

theorem phaseThreeWeakHighSharpGap_gt : (15:ℝ)/2000000<phaseThreeWeakHighSharpGap := by
  unfold phaseThreeWeakHighSharpGap
  apply (lt_div_iff₀ Mbar_pos).2
  linarith [phaseThreeWeakHighSharpMargin_gt]

theorem phase_three_weak_high_sharp_gap_of_bounds (b c X A e M K₀ K₃ : ℝ)
    (hb:L2≤b) (hc:L3 (1/3)≤c)
    (hX0:0≤X) (hX:X≤X3highSharp) (hA0:0≤A) (hA:A≤Bbar)
    (he0:0≤e) (he:e≤Ebar) (hM:0<M) (hMbar:M≤Mbar)
    (hcomp:(min (4*c/3) (2*b/3)-X/2-(2*A+X)*e)/M≤K₀-K₃) :
    phaseThreeWeakHighSharpGap≤K₀-K₃ := by
  have ht := (div_le_iff₀ hM).1 hcomp
  have hmin : min (4*L3 (1/3)/3) (2*L2/3) ≤
      min (4*c/3) (2*b/3) := min_le_min (by linarith) (by linarith)
  have hp : (2*A+X)*e≤(2*Bbar+X3highSharp)*Ebar := mul_le_mul
    (by linarith) he he0 (by linarith [Bbar_nonneg])
  have hm : phaseThreeWeakHighSharpMargin≤(K₀-K₃)*M := by
    unfold phaseThreeWeakHighSharpMargin
    linarith only [hmin,hX,hp,ht]
  have hPos : 0≤phaseThreeWeakHighSharpMargin := by linarith [phaseThreeWeakHighSharpMargin_gt,Mbar_pos]
  unfold phaseThreeWeakHighSharpGap
  exact (div_le_div_of_nonneg_left hPos hM hMbar).trans ((div_le_iff₀ hM).2 hm)

#print axioms phaseThreeWeakHighSharpMargin_gt
#print axioms phaseThreeWeakHighSharpGap_gt
#print axioms phase_three_weak_high_sharp_gap_of_bounds
end NormalizedQuarticGap
