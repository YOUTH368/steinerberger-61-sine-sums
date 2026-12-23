/- SPDX-License-Identifier: MIT -/
import SharpSignedCompressedAtom
import SharpSignedGroupedStrictAtom
set_option warningAsError true
noncomputable section
open MeasureTheory Finset
namespace SineSharpLower
open SineSquareTail

/-- Every nonnegative fraction in the unit half-open interval is
represented in the actual countable grid index. -/
def groupedGridFraction (p q : ℕ) (hq : 0<q) (hp : p<q) : GroupedGridPoint :=
  groupedGridPoint ⟨(q-1,q-1),⟨p,by
    have he : q-1+1=q := by omega
    simpa only [he,Nat.gcd_self] using hp⟩⟩

theorem groupedGridFraction_val (p q : ℕ) (hq : 0<q) (hp : p<q) :
    (groupedGridFraction p q hq hp).1=(p:ℝ)/(q:ℝ) := by
  have he : q-1+1=q := by omega
  simp only [groupedGridFraction,groupedGridPoint,squareGridPoint,he,Nat.gcd_self]

/-- Paper-facing atom formula for any reduced rational, without
mentioning the grid-index subtype. -/
theorem signedGroupedGridMeasure_rational_atom_eq_compressed_squares (b : ℕ→ℝ)
    (hb : Summable (fun i=>|b i|)) (p q : ℕ) (hq : 0<q) (hp : p<q) (hc : q.Coprime p) :
    (signedGroupedGridMeasure b).real {(p:ℝ)/(q:ℝ)} =
      (1/(2*(q:ℝ)))*(∑' i : ℕ,
        (∑ j∈range (i+1), b (q*(j+1)-1))^2/(((i:ℝ)+1)*((i:ℝ)+2))) := by
  have h := signedGroupedGridMeasure_atom_eq_compressed_squares b hb
    (groupedGridFraction p q hq hp) p q hq hp hc (groupedGridFraction_val p q hq hp)
  simpa only [groupedGridFraction_val] using h

/-- The atom at a reduced p/q is strictly positive exactly when
there is a nonzero weight at some positive multiple of q. -/
theorem signedGroupedGridMeasure_rational_atom_pos_iff (b : ℕ→ℝ)
    (hb : Summable (fun i=>|b i|)) (p q : ℕ) (hq : 0<q) (hp : p<q) (hc : q.Coprime p) :
    0<(signedGroupedGridMeasure b).real {(p:ℝ)/(q:ℝ)} ↔
      ∃ i : ℕ, q∣i+1 ∧ b i≠0 := by
  let r := groupedGridFraction p q hq hp
  have hr := groupedGridFraction_val p q hq hp
  rw [← hr,signedGroupedGridMeasure_atom b hb r]
  exact groupedSignedMass_pos_iff_resonant b hb r p q hq hp hc hr

/-- The atom mass depends only on the reduced denominator, even
for signed families. -/
theorem signedGroupedGridMeasure_rational_atom_eq_of_same_denominator (b : ℕ→ℝ)
    (hb : Summable (fun i=>|b i|)) (p p' q : ℕ) (hq : 0<q)
    (hp : p<q) (hp' : p'<q) (hc : q.Coprime p) (hc' : q.Coprime p') :
    (signedGroupedGridMeasure b).real {(p:ℝ)/(q:ℝ)} =
      (signedGroupedGridMeasure b).real {(p':ℝ)/(q:ℝ)} := by
  rw [signedGroupedGridMeasure_rational_atom_eq_compressed_squares b hb p q hq hp hc,
    signedGroupedGridMeasure_rational_atom_eq_compressed_squares b hb p' q hq hp' hc']

#print axioms signedGroupedGridMeasure_rational_atom_eq_compressed_squares
#print axioms signedGroupedGridMeasure_rational_atom_pos_iff
#print axioms signedGroupedGridMeasure_rational_atom_eq_of_same_denominator
end SineSharpLower
