/- SPDX-License-Identifier: MIT -/
import SharpSignedAtomSquares
set_option warningAsError true
noncomputable section
open Filter Finset Set
open scoped Topology
namespace SineSharpLower

/-- Zero-based index of the (i+1)-st multiple of q. -/
def compressedAtomIndex (q i : ℕ) : ℕ := q*(i+1)-1

def compressedAtomWeights (b : ℕ→ℝ) (q : ℕ) : ℕ→ℝ :=
  fun i=>b (compressedAtomIndex q i)

theorem compressedAtomIndex_succ (q i : ℕ) (hq : 0<q) :
    compressedAtomIndex q i+1=q*(i+1) := by
  unfold compressedAtomIndex
  have : 0<q*(i+1) := Nat.mul_pos hq (Nat.succ_pos _)
  omega

theorem compressedAtomIndex_injective (q : ℕ) (hq : 0<q) :
    Function.Injective (compressedAtomIndex q) := by
  intro i j h
  have he : q*(i+1)=q*(j+1) := by
    rw [← compressedAtomIndex_succ q i hq,← compressedAtomIndex_succ q j hq,h]
  exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hq he)

theorem compressedAtomIndex_range (q i : ℕ) (hq : 0<q) :
    i∈Set.range (compressedAtomIndex q) ↔ q∣i+1 := by
  constructor
  · rintro ⟨j,rfl⟩
    rw [compressedAtomIndex_succ q j hq]
    exact dvd_mul_right q _
  · rintro ⟨k,hk⟩
    have hk0 : 0<k := by
      by_contra! h
      have hk' : k=0 := by omega
      rw [hk',mul_zero] at hk
      omega
    refine ⟨k-1,?_⟩
    have he := compressedAtomIndex_succ q (k-1) hq
    have h : k-1+1=k := by omega
    rw [h,← hk] at he
    omega

theorem compressedAtomIndex_max (q i j : ℕ) (hq : 0<q) :
    max (compressedAtomIndex q i) (compressedAtomIndex q j)+1 =
      q*(max i j+1) := by
  rw [← max_add_add_right,compressedAtomIndex_succ q i hq,
    compressedAtomIndex_succ q j hq,← max_add_add_right, Nat.mul_max_mul_left]

theorem compressedAtomWeights_summable (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (q : ℕ) (hq : 0<q) : Summable (fun i=>|compressedAtomWeights b q i|) := by
  exact hb.comp_injective (compressedAtomIndex_injective q hq)

/-- Reindex the sparse atom kernel by the genuine sequence of multiples of q.
The denominator contributes exactly the factor 1/q. -/
theorem signedSparseAtomKernel_eq_compressed (b : ℕ→ℝ) (q : ℕ) (hq : 0<q) :
    (∑' z : ℕ×ℕ,signedAtomKernel (fun i=>if q∣i+1 then b i else 0) z.1 z.2)
    = (1/(q:ℝ))*(∑' z : ℕ×ℕ,signedAtomKernel (compressedAtomWeights b q) z.1 z.2) := by
  classical
  let f := fun z : ℕ×ℕ=>signedAtomKernel (fun i=>if q∣i+1 then b i else 0) z.1 z.2
  let e := fun z : ℕ×ℕ=>(compressedAtomIndex q z.1,compressedAtomIndex q z.2)
  have hE : Function.Injective e := by
    intro x y h
    exact Prod.ext (compressedAtomIndex_injective q hq (congrArg Prod.fst h))
      (compressedAtomIndex_injective q hq (congrArg Prod.snd h))
  have hs : Function.support f ⊆ Set.range e := by
    intro z hz
    have hz' : f z≠0 := hz
    have h₁ : q∣z.1+1 := by
      by_contra! h
      exact hz' (by simp [f,signedAtomKernel,h])
    have h₂ : q∣z.2+1 := by
      by_contra! h
      exact hz' (by simp [f,signedAtomKernel,h])
    obtain ⟨i,hi⟩ := (compressedAtomIndex_range q z.1 hq).2 h₁
    obtain ⟨j,hj⟩ := (compressedAtomIndex_range q z.2 hq).2 h₂
    exact ⟨(i,j),Prod.ext hi hj⟩
  change (∑' z,f z)=_
  rw [← hE.tsum_eq hs,← tsum_mul_left]
  apply tsum_congr
  intro z
  have h₁ : q∣compressedAtomIndex q z.1+1 := (compressedAtomIndex_range q _ hq).1 ⟨_,rfl⟩
  have h₂ : q∣compressedAtomIndex q z.2+1 := (compressedAtomIndex_range q _ hq).1 ⟨_,rfl⟩
  unfold f e signedAtomKernel compressedAtomWeights
  simp only [h₁,h₂,if_true]
  have he := congrArg (fun n : ℕ=>(n:ℝ)) (compressedAtomIndex_max q z.1 z.2 hq)
  push_cast at he
  simp only [Nat.cast_max]
  rw [he]
  have hqR : (q:ℝ)≠0 := by positivity
  field_simp [hqR]

#print axioms signedSparseAtomKernel_eq_compressed
#print axioms compressedAtomWeights_summable
end SineSharpLower
