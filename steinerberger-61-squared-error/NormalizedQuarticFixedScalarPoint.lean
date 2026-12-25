/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFixedCorrectionRecurrence
import NormalizedQuarticScalarPoint
import NormalizedQuarticOriginProfile
import QuarticProfileSharperFar
set_option warningAsError true
noncomputable section
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate

def fixedGamma : FixedEnclosure := ⟨576000000000,578000000000⟩

def fixedScalarNear (n d un ud j : ℤ) : FixedEnclosure :=
  ((fixedCorrectionRecPoly n d).add (fixedLogDyadic un ud j).neg).add fixedGamma.neg |>.widen 2

theorem fixedScalarNear_contains (n d un ud j : ℤ)
    (hn:0<n) (hd:0<d) (hun:0<un) (hud:0<ud)
    (hz16:(n:ℝ)/(d:ℝ)≤16)
    (hU:1≤(un:ℝ)/(ud:ℝ)) (hU2:(un:ℝ)/(ud:ℝ)≤2)
    (he:(n:ℝ)/(d:ℝ)=(2:ℝ)^j*((un:ℝ)/(ud:ℝ))) :
    (fixedScalarNear n d un ud j).contains fixedLogD (originScalar ((n:ℝ)/(d:ℝ))) := by
  let z : ℝ := (n:ℝ)/(d:ℝ)
  let P := fixedCorrectionRecPoly n d
  let L := fixedLogDyadic un ud j
  have hz : 0<z := by unfold z; positivity
  have hc := fixedCorrectionRecPoly_contains n d hd
  have hl := fixedLogDyadic_contains un ud j hud hun hU hU2
  have he' : (2:ℝ)^j*((un:ℝ)/(ud:ℝ))=z := he.symm
  rw [he'] at hl
  have hD : 0<fixedLogD := by norm_num [fixedLogD]
  have hg : fixedGamma.contains fixedLogD Real.eulerMascheroniConstant := by
    unfold fixedGamma FixedEnclosure.contains fixedLogD
    norm_num
    constructor <;> linarith [gamma_bounds_tight.1,gamma_bounds_tight.2]
  have hh := fixedAdd_contains fixedLogD P L.neg _ _ hc (fixedNeg_contains fixedLogD L _ hl)
  have h2 := fixedAdd_contains fixedLogD (P.add L.neg) fixedGamma.neg _ _ hh (fixedNeg_contains fixedLogD fixedGamma _ hg)
  apply fixedWiden_contains fixedLogD 2 _ _ _ hD h2
  have h := profile_eq_correction (z/(2*Real.pi)) (by positivity : 0≤z/(2*Real.pi))
  rw [show 2*Real.pi*(z/(2*Real.pi))=z by field_simp] at h
  unfold originScalar
  change |-cosTailErrorProfile (z/(2*Real.pi))-(correctionPolynomial z 31 + -Real.log z + -Real.eulerMascheroniConstant)|≤_
  rw [h]
  have hc' := correctionPolynomial_error z hz.le hz16
  convert hc' using 1
  · congr 1
    ring
  · norm_num [fixedLogD]

/-- Tail enclosure uses the already proved, twice integrated scalar bound. -/
def fixedScalarFar (n d : ℤ) : FixedEnclosure :=
  let U := FixedEnclosure.ofFraction fixedLogD (d*n + 2*d*d) (n*n)
  ⟨-U.hi,U.hi⟩

theorem fixedScalarFar_contains (n d : ℤ) (hn:0<n) (hd:0<d) :
    (fixedScalarFar n d).contains fixedLogD (originScalar ((n:ℝ)/(d:ℝ))) := by
  let z : ℝ := (n:ℝ)/(d:ℝ)
  let U := FixedEnclosure.ofFraction fixedLogD (d*n+2*d*d) (n*n)
  have hz:0<z:=by unfold z; positivity
  have hU := fixedFraction_contains fixedLogD (d*n+2*d*d) (n*n) (by norm_num [fixedLogD]) (by positivity)
  have h := actual_positive_profile_scaled_abs_sharper_far z hz
  have he : 1/z+2/z^2 = ((d*n+2*d*d:ℤ):ℝ)/((n*n:ℤ):ℝ) := by
    unfold z
    push_cast
    field_simp
  have ha:|originScalar z|≤(U.hi:ℝ)/(fixedLogD:ℝ) := by
    unfold originScalar
    rw [abs_neg]
    exact (h.trans_eq he).trans hU.2
  rw [abs_le] at ha
  change ((-U.hi:ℤ):ℝ)/(fixedLogD:ℝ)≤originScalar z ∧ originScalar z≤_
  push_cast
  rw [neg_div]
  exact ha
#print axioms fixedScalarNear_contains
#print axioms fixedScalarFar_contains
end NormalizedQuarticGap
