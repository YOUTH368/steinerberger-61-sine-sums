/- SPDX-License-Identifier: MIT -/
import SharpSignedGroupedKernel
import SharpSignedAtomStrictPositive
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set
namespace SineSharpLower
open SineSquareTail

/-- Exact support criterion for a reduced rational atom: it is strictly
positive exactly when at least one of the resonating signed weights
is nonzero. Cancellation cannot remove such an atom. -/
theorem groupedSignedMass_pos_iff_resonant (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (r : GroupedGridPoint) (p q : ℕ) (hq : 0<q) (hp : p<q) (hc : q.Coprime p)
    (hr : r.1=(p:ℝ)/(q:ℝ)) :
    0<groupedSignedMass b r ↔ ∃ i : ℕ, q∣i+1 ∧ b i≠0 := by
  classical
  let w := fun i : ℕ=>if q∣i+1 then b i else 0
  have hw : Summable (fun i=>|w i|) := by
    apply hb.of_nonneg_of_le (fun _=>abs_nonneg _)
    intro i
    unfold w
    split_ifs <;> simp
  rw [groupedSignedMass_eq_kernel b hb r p q hq hp hc hr]
  change 0<(1/2)*(∑' z : ℕ×ℕ,signedAtomKernel w z.1 z.2) ↔ _
  constructor
  · intro h
    by_contra! hn
    have hw0 (i : ℕ) : w i=0 := by
      by_cases hi : q∣i+1
      · simp [w,hi,hn i hi]
      · simp [w,hi]
    have ht : (∑' z : ℕ×ℕ,signedAtomKernel w z.1 z.2)=0 := by
      simp [signedAtomKernel,hw0]
    rw [ht,mul_zero] at h
    exact (lt_irrefl _ h).elim
  · rintro ⟨i,hi,hb'⟩
    have hwNZ : ∃ j,w j≠0 := ⟨i,by simpa [w,hi] using hb'⟩
    exact mul_pos (by norm_num) (signedAtomKernel_tsum_pos w hw hwNZ)

/-- Distinguished rational grid atom at 0. -/
def groupedGridZero : GroupedGridPoint :=
  ⟨0,⟨⟨(0,0),⟨0,by norm_num⟩⟩,by norm_num [squareGridPoint]⟩⟩

theorem groupedGridZero_mass_pos (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (hNZ : ∃ i,b i≠0) : 0<groupedSignedMass b groupedGridZero := by
  apply (groupedSignedMass_pos_iff_resonant b hb groupedGridZero 0 1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [groupedGridZero])).2
  obtain ⟨i,hi⟩ := hNZ
  exact ⟨i,one_dvd _,hi⟩

#print axioms groupedSignedMass_pos_iff_resonant
#print axioms groupedGridZero_mass_pos
end SineSharpLower
