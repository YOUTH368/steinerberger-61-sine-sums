/- SPDX-License-Identifier: MIT -/
import TotientPowerTailBase
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
set_option warningAsError true
noncomputable section
open ArithmeticFunction Filter Set MeasureTheory
open scoped Topology
namespace SineGeneralP

def realMoebius (d : ℕ) : ℝ := ArithmeticFunction.moebius d

theorem realMoebius_abs_le_one (d : ℕ) : |realMoebius d|≤1 := by
  unfold realMoebius
  exact_mod_cast (abs_moebius_le_one (n:=d))

theorem totient_moebius_divisors (n : ℕ) (hn : 0<n) :
    (Nat.totient n:ℝ) = ∑ x ∈ n.divisorsAntidiagonal,realMoebius x.1*(x.2:ℝ) := by
  have h := (sum_eq_iff_sum_mul_moebius_eq (R:=ℝ)
      (f:=fun n => (Nat.totient n:ℝ)) (g:=fun n => (n:ℝ))).mp
        (fun k _ => by exact_mod_cast Nat.sum_totient k) n hn
  exact h.symm

def moebiusPower (s : ℝ) (d : ℕ) : ℝ := realMoebius d*(d:ℝ)^(-s)

theorem moebiusPower_summable {s : ℝ} (hs : 1<s) :
    Summable (moebiusPower s) := by
  apply ((Real.summable_nat_rpow (p := -s)).mpr (by linarith)).of_norm_bounded
  intro d
  unfold moebiusPower
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (realMoebius_abs_le_one d)

theorem moebiusPower_two_tsum : (∑' d : ℕ,moebiusPower 2 d)=6/Real.pi^2 := by
  have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius (s:=2) (by norm_num)
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta (by norm_num),riemannZeta_two] at h
  have he : LSeries (fun n => (ArithmeticFunction.moebius n:ℂ)) 2 =
      ((∑' d : ℕ,moebiusPower 2 d):ℂ) := by
    unfold LSeries
    apply tsum_congr
    intro d
    by_cases hd : d=0
    · subst d
      simp [LSeries.term_zero,moebiusPower,realMoebius]
    · rw [LSeries.term_of_ne_zero hd]
      unfold moebiusPower realMoebius
      push_cast
      rw [Real.rpow_neg (Nat.cast_nonneg d),Real.rpow_two,Complex.ofReal_inv]
      push_cast
      rw [← Complex.cpow_natCast]
      norm_num
      ring
  rw [he] at h
  have h' : ((Real.pi^2/6)*(∑' d : ℕ,moebiusPower 2 d):ℝ)=1 := by exact_mod_cast h
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  apply (eq_div_iff (pow_ne_zero 2 hπ)).2
  linarith

def totientTailTerm (s : ℝ) (Q n : ℕ) : ℝ :=
  if Q<n then (Nat.totient n:ℝ)*(n:ℝ)^(-(s+1)) else 0

def totientPowerTail (s : ℝ) (Q : ℕ) : ℝ := ∑' n : ℕ,totientTailTerm s Q n

def moebiusTailPair (s : ℝ) (Q : ℕ) (z : ℕ×ℕ) : ℝ :=
  if Q<z.1*z.2 then moebiusPower (s+1) z.1*(z.2:ℝ)^(-s) else 0

theorem moebiusTailPair_summable {s : ℝ} (hs : 1<s) (Q : ℕ) :
    Summable (moebiusTailPair s Q) := by
  let A (d : ℕ) := (d:ℝ)^(-(s+1))
  let B (k : ℕ) := (k:ℝ)^(-s)
  have hA : Summable A := (Real.summable_nat_rpow (p := -(s+1))).mpr (by linarith)
  have hB : Summable B := (Real.summable_nat_rpow (p := -s)).mpr (by linarith)
  have hP : Summable (fun z : ℕ×ℕ => A z.1*B z.2) :=
    summable_mul_of_summable_norm hA.norm hB.norm
  apply hP.of_norm_bounded
  intro z
  unfold moebiusTailPair
  split_ifs
  · unfold moebiusPower A B
    rw [Real.norm_eq_abs,abs_mul,abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (realMoebius_abs_le_one _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · rw [norm_zero]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem totientTailTerm_eq_fiber {s : ℝ} (Q n : ℕ) :
    totientTailTerm s Q n = ∑' z : ↑((fun z : ℕ×ℕ => z.1*z.2) ⁻¹' {n}),moebiusTailPair s Q z := by
  by_cases hn : n=0
  · subst n
    unfold totientTailTerm
    simp only [Nat.not_lt_zero,if_false]
    have h (z : ↑((fun z : ℕ×ℕ => z.1*z.2) ⁻¹' {0})) : moebiusTailPair s Q z=0 := by
      have hz : z.val.1*z.val.2=0 := z.property
      simp [moebiusTailPair,hz]
    simp only [h,tsum_zero]
  · rw [show (fun z : ℕ×ℕ => z.1*z.2) ⁻¹' {n} = ↑n.divisorsAntidiagonal by
      ext z; simp [Nat.mem_divisorsAntidiagonal,hn]]
    rw [Finset.tsum_subtype']
    unfold totientTailTerm
    by_cases hQ : Q<n
    · rw [if_pos hQ,totient_moebius_divisors n (Nat.pos_of_ne_zero hn),Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨hzMul,_⟩ := Nat.mem_divisorsAntidiagonal.mp hz
      obtain ⟨hd,hk⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hz
      have hdR : 0<(z.1:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
      have hkR : 0<(z.2:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      have he : (n:ℝ)=(z.1:ℝ)*(z.2:ℝ) := by exact_mod_cast hzMul.symm
      unfold moebiusTailPair moebiusPower
      rw [hzMul,if_pos hQ,he,Real.mul_rpow hdR.le hkR.le,
        show -s=1+(-(s+1)) by ring,Real.rpow_add hkR,Real.rpow_one]
      ring
    · rw [if_neg hQ]
      symm
      apply Finset.sum_eq_zero
      intro z hz
      unfold moebiusTailPair
      rw [(Nat.mem_divisorsAntidiagonal.mp hz).1,if_neg hQ]

/-- Exact unnormalized totient tail as a Möbius sum of ordinary power tails. -/
theorem totientPowerTail_convolution {s : ℝ} (hs : 1<s) (Q : ℕ) :
    totientPowerTail s Q =
      ∑' d : ℕ,moebiusPower (s+1) d*discretePowerTail s (Q/d) := by
  have hsum := moebiusTailPair_summable hs Q
  have hfiber := (hsum.hasSum.tsum_fiberwise (fun z : ℕ×ℕ => z.1*z.2)).tsum_eq
  unfold totientPowerTail
  simp_rw [totientTailTerm_eq_fiber] 
  rw [hfiber,hsum.tsum_prod]
  apply tsum_congr
  intro d
  by_cases hd : d=0
  · subst d
    simp [moebiusTailPair,moebiusPower,realMoebius]
  · have hd0 : 0<d := Nat.pos_of_ne_zero hd
    let f (k : ℕ) := moebiusTailPair s Q (d,k)
    let g (k : ℕ) := k+Q/d+1
    have hg : Function.Injective g := by intro i j h; dsimp [g] at h; omega
    have hsup : Function.support f ⊆ Set.range g := by
      intro k hk
      have hlt : Q<d*k := by
        by_contra h
        apply hk
        simp only [f,moebiusTailPair,if_neg h]
      have hlt' : Q/d<k := (Nat.div_lt_iff_lt_mul hd0).2 (by simpa only [Nat.mul_comm] using hlt)
      refine ⟨k-Q/d-1,?_⟩
      dsimp [g]
      omega
    have hre := hg.tsum_eq hsup
    change (∑' k,f k) = _
    rw [← hre]
    unfold discretePowerTail
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    have hlt : Q<d*g k := by
      rw [Nat.mul_comm]
      apply (Nat.div_lt_iff_lt_mul hd0).mp
      dsimp [g]
      omega
    simp [f,g,moebiusTailPair,hlt]

theorem totientPowerTail_shifted (s : ℝ) (Q : ℕ) :
    totientPowerTail s Q = ∑' k : ℕ,(Nat.totient (k+Q+1):ℝ)*((k+Q+1:ℕ):ℝ)^(-(s+1)) := by
  unfold totientPowerTail
  let g (k : ℕ) := k+Q+1
  have hg : Function.Injective g := by intro i j h; dsimp [g] at h; omega
  have hsup : Function.support (totientTailTerm s Q) ⊆ Set.range g := by
    intro k hk
    have hlt : Q<k := by
      by_contra h
      apply hk
      simp [totientTailTerm,h]
    refine ⟨k-Q-1,?_⟩
    dsimp [g]
    omega
  rw [← hg.tsum_eq hsup]
  apply tsum_congr
  intro k
  have hlt : Q<g k := by dsimp [g]; omega
  simp [totientTailTerm,hlt,g]

#print axioms totient_moebius_divisors
#print axioms moebiusPower_two_tsum
#print axioms totientPowerTail_convolution
#print axioms totientPowerTail_shifted
end SineGeneralP
