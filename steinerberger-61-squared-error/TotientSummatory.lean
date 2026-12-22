/- SPDX-License-Identifier: MIT -/
import TotientPowerAsymptotic
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Topology
namespace SineGeneralP

def totientPrefix (N : ℕ) : ℝ := ∑ n ∈ Finset.range (N+1),(Nat.totient n:ℝ)

def totientPrefixTerm (N n : ℕ) : ℝ :=
  if 0<n ∧ n≤N then (Nat.totient n:ℝ) else 0

def moebiusPrefixPair (N : ℕ) (z : ℕ×ℕ) : ℝ :=
  if 0<z.1*z.2 ∧ z.1*z.2≤N then realMoebius z.1*(z.2:ℝ) else 0

theorem moebiusPrefixPair_summable (N : ℕ) : Summable (moebiusPrefixPair N) := by
  apply summable_of_ne_finset_zero (s:=((Finset.range (N+1)) ×ˢ (Finset.range (N+1))))
  intro z hz
  unfold moebiusPrefixPair
  split_ifs with hh
  · exfalso
    have hd : 0<z.1 := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hh; omega)
    have hk : 0<z.2 := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hh; omega)
    have hdl : z.1≤N := (Nat.le_mul_of_pos_right z.1 hk).trans hh.2
    have hkl : z.2≤N := (Nat.le_mul_of_pos_left z.2 hd).trans hh.2
    exact hz (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩)
  · rfl

theorem totientPrefixTerm_eq_fiber (N n : ℕ) :
    totientPrefixTerm N n = ∑' z : ↑((fun z : ℕ×ℕ => z.1*z.2) ⁻¹' {n}),moebiusPrefixPair N z := by
  by_cases hn : n=0
  · subst n
    have h (z : ↑((fun z : ℕ×ℕ => z.1*z.2) ⁻¹' {0})) : moebiusPrefixPair N z=0 := by
      have hz : z.val.1*z.val.2=0 := z.property
      simp [moebiusPrefixPair,hz]
    simp only [h,tsum_zero,totientPrefixTerm,Nat.lt_irrefl,false_and,if_false]
  · rw [show (fun z : ℕ×ℕ => z.1*z.2) ⁻¹' {n} = ↑n.divisorsAntidiagonal by
      ext z; simp [Nat.mem_divisorsAntidiagonal,hn]]
    rw [Finset.tsum_subtype']
    unfold totientPrefixTerm
    by_cases hN : n≤N
    · rw [if_pos ⟨Nat.pos_of_ne_zero hn,hN⟩,totient_moebius_divisors n (Nat.pos_of_ne_zero hn)]
      apply Finset.sum_congr rfl
      intro z hz
      simp [moebiusPrefixPair,(Nat.mem_divisorsAntidiagonal.mp hz).1,Nat.pos_of_ne_zero hn,hN]
    · rw [if_neg (fun h => hN h.2)]
      symm
      apply Finset.sum_eq_zero
      intro z hz
      simp [moebiusPrefixPair,(Nat.mem_divisorsAntidiagonal.mp hz).1,hN]

theorem totientPrefix_eq_tsum (N : ℕ) : totientPrefix N = ∑' n,totientPrefixTerm N n := by
  unfold totientPrefix
  rw [tsum_eq_sum (s:=Finset.range (N+1))]
  · apply Finset.sum_congr rfl
    intro n hn
    by_cases hn0 : n=0
    · subst n; simp [totientPrefixTerm]
    · rw [totientPrefixTerm,if_pos ⟨Nat.pos_of_ne_zero hn0,by
        have hh := Finset.mem_range.mp hn
        omega⟩]
  · intro n hn
    unfold totientPrefixTerm
    have h : ¬n≤N := by
      intro h
      apply hn
      exact Finset.mem_range.mpr (by omega)
    simp [h]

theorem sum_natCast_range_succ (N : ℕ) :
    (∑ k ∈ Finset.range (N+1),(k:ℝ))=(N:ℝ)*((N:ℝ)+1)/2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    push_cast
    ring

theorem totientPrefix_convolution (N : ℕ) :
    totientPrefix N = ∑' d : ℕ,realMoebius d*(((N/d:ℕ):ℝ)*(((N/d:ℕ):ℝ)+1)/2) := by
  have hsum := moebiusPrefixPair_summable N
  have hfiber := (hsum.hasSum.tsum_fiberwise (fun z : ℕ×ℕ => z.1*z.2)).tsum_eq
  rw [totientPrefix_eq_tsum]
  simp_rw [totientPrefixTerm_eq_fiber]
  rw [hfiber,hsum.tsum_prod]
  apply tsum_congr
  intro d
  by_cases hd : d=0
  · subst d
    simp [moebiusPrefixPair,realMoebius]
  · have hd0 : 0<d := Nat.pos_of_ne_zero hd
    rw [tsum_eq_sum (s:=Finset.range (N/d+1))]
    · rw [← sum_natCast_range_succ,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hk0 : k=0
      · subst k
        simp [moebiusPrefixPair]
      · have hkl : k≤N/d := by
          have h := Finset.mem_range.mp hk
          omega
        have hh := (Nat.le_div_iff_mul_le hd0).mp hkl
        unfold moebiusPrefixPair
        rw [if_pos ⟨Nat.mul_pos hd0 (Nat.pos_of_ne_zero hk0),by simpa only [Nat.mul_comm] using hh⟩]
    · intro k hk
      have hkl : ¬k≤N/d := by
        intro h
        apply hk
        exact Finset.mem_range.mpr (by omega)
      unfold moebiusPrefixPair
      rw [if_neg (fun h => hkl ((Nat.le_div_iff_mul_le hd0).mpr (by simpa only [Nat.mul_comm] using h.2)))]

#print axioms totientPrefix_convolution
end SineGeneralP
