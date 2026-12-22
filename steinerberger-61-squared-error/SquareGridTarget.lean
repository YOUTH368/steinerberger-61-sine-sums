/- SPDX-License-Identifier: MIT -/
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

open scoped BigOperators
namespace SineSquareTail

private theorem complex_grid_sum_nat (g m : ℕ) (hg : g ≠ 0) :
    (∑ k ∈ Finset.range g, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / g))^(m*k)) =
      if g ∣ m then (g:ℂ) else 0 := by
  simp only [pow_mul]
  let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / g)
  change ∑ k ∈ Finset.range g, (z ^ m) ^ k = _
  have hz : IsPrimitiveRoot z g := Complex.isPrimitiveRoot_exp g hg
  split_ifs with h
  · have he : z ^ m = 1 := (hz.pow_eq_one_iff_dvd m).mpr h
    simp [he]
  · have he : z ^ m ≠ 1 := fun h1 => h ((hz.pow_eq_one_iff_dvd m).mp h1)
    have hpow : (z ^ m) ^ g = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have hsum := geom_sum_mul (z ^ m) g
    rw [hpow, sub_self] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr he)

theorem cosine_grid_sum_nat (g m : ℕ) (hg : 0 < g) :
    (∑ r ∈ Finset.range g, Real.cos (2*Real.pi*(m:ℝ)*((r:ℝ)/(g:ℝ)))) =
      if g ∣ m then (g:ℝ) else 0 := by
  have hc := congrArg Complex.re (complex_grid_sum_nat g m hg.ne')
  rw [Complex.re_sum] at hc
  have hterm (r : ℕ) :
      (((Complex.exp (2 * (Real.pi : ℂ) * Complex.I / g))^(m*r))).re =
        Real.cos (2*Real.pi*(m:ℝ)*((r:ℝ)/(g:ℝ))) := by
    rw [← Complex.exp_nat_mul]
    have heq : (((m*r:ℕ):ℂ)*(2*(Real.pi:ℂ)*Complex.I/(g:ℂ))) =
        ((2*Real.pi*(m:ℝ)*((r:ℝ)/(g:ℝ)):ℝ):ℂ)*Complex.I := by
      push_cast
      ring
    rw [heq,Complex.exp_ofReal_mul_I_re]
  simp_rw [hterm] at hc
  split_ifs at hc ⊢ <;> simpa using hc

theorem cosine_grid_sum (g : ℕ) (hg : 0 < g) (h : ℤ) :
    (∑ r ∈ Finset.range g, Real.cos (2*Real.pi*(h:ℝ)*((r:ℝ)/(g:ℝ)))) =
      if (g:ℤ) ∣ h then (g:ℝ) else 0 := by
  cases h with
  | ofNat m =>
    change (∑ r ∈ Finset.range g, Real.cos (2*Real.pi*((m:ℤ):ℝ)*((r:ℝ)/(g:ℝ)))) =
      if (g:ℤ) ∣ (m:ℤ) then (g:ℝ) else 0
    simpa only [Int.cast_natCast,Int.natCast_dvd_natCast] using cosine_grid_sum_nat g m hg
  | negSucc m =>
    have h : (Int.negSucc m:ℤ) = -((m+1:ℕ):ℤ) := rfl
    rw [h]
    simp only [dvd_neg, Int.cast_neg,Int.cast_natCast,Int.natCast_dvd_natCast,mul_neg,
      neg_mul,Real.cos_neg]
    exact cosine_grid_sum_nat g (m+1) hg

/-- Complete rational-grid functional used by the candidate L² limit. -/
noncomputable def squareGridWeight (a : ℕ → ℝ) (z : ℕ×ℕ) : ℝ :=
  a z.1*a z.2/(2*max ((z.1:ℝ)+1) ((z.2:ℝ)+1))

noncomputable def squareGridEval (a : ℕ → ℝ) (ψ : ℝ → ℝ) : ℝ :=
  ∑' z : ℕ×ℕ, squareGridWeight a z *
    ∑ r ∈ Finset.range ((z.1+1).gcd (z.2+1)),
      ψ ((r:ℝ)/((z.1+1).gcd (z.2+1):ℕ))

theorem squareGridWeight_nonneg (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (z : ℕ×ℕ) :
    0 ≤ squareGridWeight a z := by
  unfold squareGridWeight
  exact div_nonneg (mul_nonneg (ha _) (ha _)) (by positivity)

theorem squareGridWeight_mass_bound (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (z : ℕ×ℕ) :
    squareGridWeight a z * ((z.1+1).gcd (z.2+1):ℕ) ≤ a z.1*a z.2/2 := by
  let M := max ((z.1:ℝ)+1) ((z.2:ℝ)+1)
  have hM : 0 < M := by dsimp [M]; positivity
  have hg : ((z.1+1).gcd (z.2+1):ℕ) ≤ z.1+1 := Nat.gcd_le_left _ (Nat.succ_pos _)
  have hg' : (((z.1+1).gcd (z.2+1):ℕ):ℝ) ≤ M := by
    exact (by exact_mod_cast hg : (((z.1+1).gcd (z.2+1):ℕ):ℝ) ≤ (z.1:ℝ)+1).trans (le_max_left _ _)
  change a z.1*a z.2/(2*M)*(((z.1+1).gcd (z.2+1):ℕ):ℝ) ≤ _
  calc
    _ ≤ a z.1*a z.2/(2*M)*M := mul_le_mul_of_nonneg_left hg' (div_nonneg (mul_nonneg (ha _) (ha _)) (by positivity))
    _ = a z.1*a z.2/2 := by field_simp

theorem squareGridEval_summable (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (hs : Summable a)
    (ψ : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hψ : ∀ x, |ψ x| ≤ B) :
    Summable (fun z : ℕ×ℕ => squareGridWeight a z *
      ∑ r ∈ Finset.range ((z.1+1).gcd (z.2+1)),
        ψ ((r:ℝ)/((z.1+1).gcd (z.2+1):ℕ))) := by
  apply Summable.of_norm
  have hp := ((hs.mul_of_nonneg hs ha ha).div_const 2).mul_right B
  apply hp.of_nonneg_of_le (fun _ => norm_nonneg _) 
  intro z
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (squareGridWeight_nonneg a ha z)]
  have hsum : |∑ r ∈ Finset.range ((z.1+1).gcd (z.2+1)),
      ψ ((r:ℝ)/((z.1+1).gcd (z.2+1):ℕ))| ≤ (((z.1+1).gcd (z.2+1):ℕ):ℝ)*B := by
    calc
      _ ≤ ∑ r ∈ Finset.range ((z.1+1).gcd (z.2+1)), |ψ ((r:ℝ)/((z.1+1).gcd (z.2+1):ℕ))| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le (s:=Finset.range ((z.1+1).gcd (z.2+1))) (f:=fun r => ψ ((r:ℝ)/((z.1+1).gcd (z.2+1):ℕ)))
      _ ≤ ∑ _r ∈ Finset.range ((z.1+1).gcd (z.2+1)), B := Finset.sum_le_sum fun r _ => hψ _
      _ = _ := by simp
  calc
    _ ≤ squareGridWeight a z * ((((z.1+1).gcd (z.2+1):ℕ):ℝ)*B) :=
      mul_le_mul_of_nonneg_left hsum (squareGridWeight_nonneg a ha z)
    _ = (squareGridWeight a z * ((z.1+1).gcd (z.2+1):ℕ))*B := by ring
    _ ≤ (a z.1*a z.2/2)*B := mul_le_mul_of_nonneg_right (squareGridWeight_mass_bound a ha z) hB

theorem squareGridEval_cos (a : ℕ → ℝ) (h : ℤ) :
    squareGridEval a (fun x => Real.cos (2*Real.pi*(h:ℝ)*x)) =
      ∑' z : ℕ×ℕ, a z.1*a z.2*
        (if (Int.gcd (z.1+1:ℕ) (z.2+1:ℕ):ℤ) ∣ h then
          (Int.gcd (z.1+1:ℕ) (z.2+1:ℕ):ℝ)/(2*max ((z.1:ℝ)+1) ((z.2:ℝ)+1)) else 0) := by
  unfold squareGridEval
  apply tsum_congr
  intro z
  let g := (z.1+1).gcd (z.2+1)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
  have he : Int.gcd (z.1+1:ℕ) (z.2+1:ℕ) = g := by rfl
  have hs : (∑ r ∈ Finset.range g, Real.cos (2*Real.pi*(h:ℝ)*((r:ℝ)/(g:ℝ)))) =
      if (g:ℤ) ∣ h then (g:ℝ) else 0 := by
    exact cosine_grid_sum g hg h
  change squareGridWeight a z * (∑ r ∈ Finset.range g, Real.cos (2*Real.pi*(h:ℝ)*((r:ℝ)/(g:ℝ)))) = _
  rw [hs,he]
  unfold squareGridWeight
  split_ifs <;> ring

theorem rational_grid_indicator (g p q : ℕ) (hg : 0 < g) (hq : 0 < q)
    (hp : p < q) (hcop : q.Coprime p) :
    (∑ r ∈ Finset.range g, if (r:ℝ)/(g:ℝ)=(p:ℝ)/(q:ℝ) then (1:ℝ) else 0) =
      if q ∣ g then 1 else 0 := by
  have hgR : (0:ℝ) < g := by exact_mod_cast hg
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have heq (r : ℕ) :
      (r:ℝ)/(g:ℝ)=(p:ℝ)/(q:ℝ) ↔ r*q=p*g := by
    rw [div_eq_div_iff hgR.ne' hqR.ne']
    constructor <;> intro hr <;> exact_mod_cast hr
  simp_rw [heq]
  by_cases hd : q ∣ g
  · obtain ⟨k,hk⟩ := hd
    have hk' : 0 < k := by
      by_contra! h
      have h0 : k=0 := by omega
      simp [h0] at hk
      omega
    have hr : p*k < g := by rw [hk]; exact Nat.mul_lt_mul_of_pos_right hp hk'
    rw [if_pos ⟨k,hk⟩,Finset.sum_eq_single (p*k)]
    · rw [if_pos (by rw [hk]; ring)]
    · intro r _ hne
      rw [if_neg]
      intro hh
      rw [hk,show p*(q*k)=(p*k)*q by ring] at hh
      exact hne (Nat.eq_of_mul_eq_mul_right hq hh)
    · intro hnot
      exact (hnot (Finset.mem_range.mpr hr)).elim
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro r _
    rw [if_neg]
    intro hr
    have hdiv : q ∣ p*g := by rw [← hr]; exact dvd_mul_left q r
    exact hd (hcop.dvd_of_dvd_mul_left hdiv)


#print axioms rational_grid_indicator
#print axioms cosine_grid_sum
#print axioms squareGridEval_summable
#print axioms squareGridEval_cos
end SineSquareTail

