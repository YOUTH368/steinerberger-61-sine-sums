/- SPDX-License-Identifier: MIT -/
import SharpSignedGridGrouping
import SharpSignedAtomInfinite
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set Finset
namespace SineSharpLower
open SineSquareTail

/-- Each distinct grid point has a reduced nonnegative fraction
representation, including 0=0/1. -/
theorem groupedGridPoint_reduced_fraction (r : GroupedGridPoint) :
    ∃ p q : ℕ, 0<q ∧ p<q ∧ q.Coprime p ∧ r.1=(p:ℝ)/(q:ℝ) := by
  obtain ⟨i,hi⟩ := r.2
  let a := i.2.val
  let g := (i.1.1+1).gcd (i.1.2+1)
  let d := a.gcd g
  let p := a/d
  let q := g/d
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
  have ha : a<g := i.2.isLt
  have hd : 0<d := Nat.gcd_pos_of_pos_right _ hg
  have hpa : d*p=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a g)
  have hqg : d*q=g := Nat.mul_div_cancel' (Nat.gcd_dvd_right a g)
  have hq : 0<q := Nat.div_pos (Nat.gcd_le_right _ hg) hd
  have hpq : p<q := by
    by_contra! h
    have h' := Nat.mul_le_mul_left d h
    rw [hpa,hqg] at h'
    omega
  have hc : q.Coprime p := (Nat.coprime_div_gcd_div_gcd hd).symm
  refine ⟨p,q,hq,hpq,hc,?_⟩
  rw [← hi]
  change (a:ℝ)/(g:ℝ)=(p:ℝ)/(q:ℝ)
  rw [← hpa,← hqg]
  push_cast
  have hdR : 0<(d:ℝ) := by positivity
  have hqR : 0<(q:ℝ) := by positivity
  field_simp

/-- Grouped mass equals evaluation of the exact point indicator. -/
theorem groupedSignedMass_eq_indicator (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (r : GroupedGridPoint) :
    groupedSignedMass b r=squareGridEval b (fun x=>if x=r.1 then 1 else 0) := by
  classical
  let ψ := fun x : ℝ=>if x=r.1 then (1:ℝ) else 0
  have hψ (x : ℝ) : |ψ x|≤1 := by unfold ψ; split_ifs <;> norm_num
  have h := signedGridEval_eq_grouped_tsum b hb ψ 1 zero_le_one hψ
  rw [tsum_eq_single r] at h
  · simpa [ψ] using h.symm
  · intro s hs
    have hne : s.1≠r.1 := fun h=>hs (Subtype.ext h)
    simp [ψ,hne]

/-- Every grouped atom is half the positive kernel of the sparse
coefficient family at its reduced denominator. -/
theorem groupedSignedMass_eq_kernel (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (r : GroupedGridPoint) (p q : ℕ) (hq : 0<q) (hp : p<q) (hc : q.Coprime p)
    (hr : r.1=(p:ℝ)/(q:ℝ)) :
    groupedSignedMass b r = (1/2)*(∑' z : ℕ×ℕ,signedAtomKernel (fun i=>if q∣i+1 then b i else 0) z.1 z.2) := by
  classical
  rw [groupedSignedMass_eq_indicator b hb r,hr]
  unfold squareGridEval
  rw [← tsum_mul_left]
  apply tsum_congr
  intro z
  have hg : 0<(z.1+1).gcd (z.2+1) := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
  rw [rational_grid_indicator _ p q hg hq hp hc]
  simp only [Nat.dvd_gcd_iff]
  unfold squareGridWeight signedAtomKernel
  have hmax : max ((z.1:ℝ)+1) ((z.2:ℝ)+1)=((max z.1 z.2:ℕ):ℝ)+1 := by
    rw [Nat.cast_max,max_add_add_right]
  rw [hmax]
  by_cases h₁ : q∣z.1+1
  · by_cases h₂ : q∣z.2+1
    · simp [h₁,h₂]
      have hd : (max (z.1:ℝ) (z.2:ℝ)+1)≠0 := by positivity
      field_simp [hd]
    · simp [h₁,h₂]
  · by_cases h₂ : q∣z.2+1 <;> simp [h₁,h₂]

/-- Every recombined rational atom of an absolutely summable signed
coefficient family is nonnegative: no logarithmic-moment assumption
and no clipping of negative contributions. -/
theorem groupedSignedMass_kernel_nonneg (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (r : GroupedGridPoint) : 0≤groupedSignedMass b r := by
  obtain ⟨p,q,hq,hp,hc,hr⟩ := groupedGridPoint_reduced_fraction r
  rw [groupedSignedMass_eq_kernel b hb r p q hq hp hc hr]
  apply mul_nonneg (by norm_num)
  apply signedAtomKernel_tsum_nonneg
  apply hb.of_nonneg_of_le (fun i=>abs_nonneg _)
  intro i
  split_ifs <;> simp

#print axioms groupedGridPoint_reduced_fraction
#print axioms groupedSignedMass_eq_indicator
#print axioms groupedSignedMass_eq_kernel
#print axioms groupedSignedMass_kernel_nonneg
end SineSharpLower
