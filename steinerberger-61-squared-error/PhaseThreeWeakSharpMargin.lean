/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticPhaseThreeMargin
set_option warningAsError true
noncomputable section
namespace NormalizedQuarticGap

def X3sharp : ℝ := (5/8)*X5bar+6*T9bar
def phaseThreeWeakSharpMargin : ℝ :=
    min (4*L3 (1/3)/3) (2*L2/3)-X3sharp/2-(2*Bbar+X3sharp)*Ebar
def phaseThreeWeakSharpGap : ℝ := phaseThreeWeakSharpMargin/Mbar

theorem phaseThreeWeakSharpMargin_gt : (3/1000000)*Mbar<phaseThreeWeakSharpMargin := by
  norm_num [phaseThreeWeakSharpMargin,X3sharp,X5bar,T9bar,L2,L3,Bbar,Ebar,Obar,Mbar,min_def]

theorem phaseThreeWeakSharpGap_gt : (3:ℝ)/1000000<phaseThreeWeakSharpGap := by
  unfold phaseThreeWeakSharpGap
  apply (lt_div_iff₀ Mbar_pos).2
  linarith [phaseThreeWeakSharpMargin_gt]

theorem phase_three_weak_sharp_gap_of_bounds (b c X A e M K₀ K₃ : ℝ)
    (hb:L2≤b) (hc:L3 (1/3)≤c)
    (hX0:0≤X) (hX:X≤X3sharp) (hA0:0≤A) (hA:A≤Bbar)
    (he0:0≤e) (he:e≤Ebar) (hM:0<M) (hMbar:M≤Mbar)
    (hcomp:(min (4*c/3) (2*b/3)-X/2-(2*A+X)*e)/M≤K₀-K₃) :
    phaseThreeWeakSharpGap≤K₀-K₃ := by
  have ht := (div_le_iff₀ hM).1 hcomp
  have hmin : min (4*L3 (1/3)/3) (2*L2/3) ≤
      min (4*c/3) (2*b/3) := min_le_min (by linarith) (by linarith)
  have hp : (2*A+X)*e≤(2*Bbar+X3sharp)*Ebar := mul_le_mul
    (by linarith) he he0 (by linarith [Bbar_nonneg])
  have hm : phaseThreeWeakSharpMargin≤(K₀-K₃)*M := by
    unfold phaseThreeWeakSharpMargin
    linarith only [hmin,hX,hp,ht]
  have hPos : 0≤phaseThreeWeakSharpMargin := by linarith [phaseThreeWeakSharpMargin_gt,Mbar_pos]
  unfold phaseThreeWeakSharpGap
  exact (div_le_div_of_nonneg_left hPos hM hMbar).trans ((div_le_iff₀ hM).2 hm)
#print axioms phaseThreeWeakSharpMargin_gt
#print axioms phaseThreeWeakSharpGap_gt
#print axioms phase_three_weak_sharp_gap_of_bounds
end NormalizedQuarticGap
