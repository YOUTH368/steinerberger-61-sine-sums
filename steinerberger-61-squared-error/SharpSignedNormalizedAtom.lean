/- SPDX-License-Identifier: MIT -/
import SharpSignedAtomDenominator
import SharpSignedNormalizedMeasures
set_option warningAsError true
noncomputable section
open MeasureTheory Finset
namespace SineSharpLower

theorem normalizedSignedTargetMeasure_real_eq (b : ℕ→ℝ)
    (hb : Summable (fun i=>|b i|)) (hNZ : ∃ i,b i≠0) (s : Set ℝ) :
    (normalizedSignedTargetMeasure b).real s=
      (signedGroupedGridMeasure b).real s/signedGroupedTotalMass b := by
  have hC := signedGroupedTotalMass_pos b hb hNZ
  unfold normalizedSignedTargetMeasure
  rw [measureReal_def,measureReal_def]
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Actual normalized probability atom formula at any reduced rational. -/
theorem normalizedSignedTargetMeasure_rational_atom_eq_compressed_squares (b : ℕ→ℝ)
    (hb : Summable (fun i=>|b i|)) (hNZ : ∃ i,b i≠0) (p q : ℕ) (hq : 0<q) (hp : p<q)
    (hc : q.Coprime p) :
    (normalizedSignedTargetMeasure b).real {(p:ℝ)/(q:ℝ)} =
      (1/(2*(q:ℝ)*signedGroupedTotalMass b))*(∑' i : ℕ,
        (∑ j∈range (i+1), b (q*(j+1)-1))^2/(((i:ℝ)+1)*((i:ℝ)+2))) := by
  rw [normalizedSignedTargetMeasure_real_eq b hb hNZ,
    signedGroupedGridMeasure_rational_atom_eq_compressed_squares b hb p q hq hp hc]
  have hC := signedGroupedTotalMass_pos b hb hNZ
  have hqR : (q:ℝ)≠0 := by positivity
  field_simp [hqR,hC.ne']

theorem normalizedSignedTargetMeasure_rational_atom_pos_iff (b : ℕ→ℝ)
    (hb : Summable (fun i=>|b i|)) (hNZ : ∃ i,b i≠0) (p q : ℕ) (hq : 0<q) (hp : p<q)
    (hc : q.Coprime p) :
    0<(normalizedSignedTargetMeasure b).real {(p:ℝ)/(q:ℝ)} ↔
      ∃ i : ℕ, q∣i+1 ∧ b i≠0 := by
  rw [normalizedSignedTargetMeasure_real_eq b hb hNZ,
    div_pos_iff_of_pos_right (signedGroupedTotalMass_pos b hb hNZ)]
  exact signedGroupedGridMeasure_rational_atom_pos_iff b hb p q hq hp hc

#print axioms normalizedSignedTargetMeasure_rational_atom_eq_compressed_squares
#print axioms normalizedSignedTargetMeasure_rational_atom_pos_iff
end SineSharpLower
