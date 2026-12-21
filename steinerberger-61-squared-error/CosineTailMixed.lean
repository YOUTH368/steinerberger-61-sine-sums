/- SPDX-License-Identifier: MIT -/
import CosineTailL2
import ReciprocalSquareTail
import FrequencyMatch
import Mathlib.Analysis.InnerProductSpace.LinearMap

set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace

namespace SineSquareTail

def cosineTerm (a n k : ℕ) : UnitL2 :=
  (1 / ((k : ℝ) + n + 1)) • waveL2 (↑(a*(k+n+1)))

def cosineTail (a n : ℕ) : UnitL2 := ∑' k, cosineTerm a n k

private theorem hasSum_cosineTerm {a : ℕ} (ha : 0 < a) (n : ℕ) :
    HasSum (cosineTerm a n) (cosineTail a n) :=
  (summable_shifted_dilated ha n).hasSum

private theorem inner_cosineTerm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n k j : ℕ) :
    ⟪cosineTerm a n k, cosineTerm b n j⟫_ℝ =
      if a*(k+n+1) = b*(j+n+1) then 1/(2*((k : ℝ)+n+1)*((j : ℝ)+n+1)) else 0 := by
  unfold cosineTerm
  have hi : (0 : ℤ) < ↑(a*(k+n+1)) := by exact_mod_cast Nat.mul_pos ha (by omega)
  have hj : (0 : ℤ) < ↑(b*(j+n+1)) := by exact_mod_cast Nat.mul_pos hb (by omega)
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_waveL2 hi hj, Int.natCast_inj]
  split <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

/-- Exact infinite L² mixed correlation for positive coprime dilations.
The natural threshold removes precisely the terms up to n/min(a,b). -/
theorem inner_cosineTail_mul_coprime {g a b : ℕ} (hg : 0 < g)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (n : ℕ) :
    ⟪cosineTail (g*a) n, cosineTail (g*b) n⟫_ℝ =
      1/(2*(a:ℝ)*(b:ℝ)) * tail (n / min a b + 1) := by
  have hcancel (u v : ℕ) : g*u = g*v ↔ u=v :=
    ⟨Nat.eq_of_mul_eq_mul_left hg, fun h => congrArg (fun i => g*i) h⟩
  have hinner (k j : ℕ) :
      ⟪cosineTerm (g*a) n k, cosineTerm (g*b) n j⟫_ℝ =
        if a*(k+n+1) = b*(j+n+1) then 1/(2*((k:ℝ)+n+1)*((j:ℝ)+n+1)) else 0 := by
    rw [inner_cosineTerm (Nat.mul_pos hg ha) (Nat.mul_pos hg hb)]
    simp only [mul_assoc, hcancel]
  let d := n+1
  let K := n / min a b + 1
  let f (z : ℕ × ℕ) := ⟪cosineTerm (g*a) n z.1, cosineTerm (g*b) n z.2⟫_ℝ
  let e (u : ℕ) := (b*(u+K)-d, a*(u+K)-d)
  have hm : 0 < min a b := lt_min ha hb
  have hK : 0 < K := Nat.succ_pos _
  have ht (u : ℕ) : n / min a b < u+K := by dsimp [K]; omega
  have hprods (u : ℕ) : d ≤ a*(u+K) ∧ d ≤ b*(u+K) := by
    have hh := (Nat.div_lt_iff_lt_mul hm).1 (ht u)
    rw [mul_comm (u+K), ← min_mul_mul_right, lt_min_iff] at hh
    exact ⟨hh.1,hh.2⟩
  have hshift (u : ℕ) :
      (e u).1+n+1 = b*(u+K) ∧ (e u).2+n+1 = a*(u+K) := by
    obtain ⟨h₁,h₂⟩ := hprods u
    change b*(u+K)-d+n+1 = _ ∧ a*(u+K)-d+n+1 = _
    exact ⟨by omega, by omega⟩
  have hi : Function.Injective e := by
    intro u v huv
    have hf := congrArg (fun x : ℕ × ℕ => x.1+n+1) huv
    rw [(hshift u).1,(hshift v).1] at hf
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hb hf)
  have hz : ∀ z ∉ Set.range e, f z = 0 := by
    rintro ⟨k,j⟩ hkr
    unfold f
    simp only [hinner]
    split
    · rename_i he
      exfalso
      obtain ⟨t,hk,hj,hh⟩ := (frequency_match (n := n) (k := k+n+1) (j := j+n+1) ha hb hab).1 ⟨he,by omega,by omega⟩
      apply hkr
      refine ⟨t-K, ?_⟩
      have hhK : K ≤ t := by dsimp [K]; omega
      dsimp [e]
      rw [Nat.sub_add_cancel hhK, ← hk, ← hj]
      simp [d, add_assoc]
    · rfl
  have hf_eq (u : ℕ) :
      (f ∘ e) u = (1/(2*(a:ℝ)*(b:ℝ))) * (1 / ((u : ℝ)+K)^2) := by
    obtain ⟨hk,hj⟩ := hshift u
    change ⟪cosineTerm (g*a) n (e u).1, cosineTerm (g*b) n (e u).2⟫_ℝ = _
    rw [hinner]
    rw [if_pos (by rw [hk,hj]; ring)]
    have hk' : ((e u).1:ℝ)+↑n+1 = (b:ℝ)*((u:ℝ)+K) := by exact_mod_cast hk
    have hj' : ((e u).2:ℝ)+↑n+1 = (a:ℝ)*((u:ℝ)+K) := by exact_mod_cast hj
    rw [hk',hj']
    have hA : (0:ℝ) < a := by exact_mod_cast ha
    have hB : (0:ℝ) < b := by exact_mod_cast hb
    have hKR : (0:ℝ) < K := by exact_mod_cast hK
    have huK : 0 < (u:ℝ)+K := by positivity
    field_simp
  have hs : Summable (fun u : ℕ => 1 / ((u : ℝ)+K)^2) := by
    have hh := ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide)).comp_injective
      (fun i j h => Nat.add_right_cancel (m := K) h : Function.Injective (fun i => i+K))
    change Summable (fun u : ℕ => 1 / (↑(u+K) : ℝ)^2) at hh
    simpa only [Nat.cast_add] using hh
  have hc : HasSum f ((1/(2*(a:ℝ)*(b:ℝ))) * tail K) := by
    apply (hi.hasSum_iff hz).1
    rw [funext hf_eq]
    exact hs.hasSum.mul_left (1/(2*(a:ℝ)*(b:ℝ)))
  have hrow (k : ℕ) : HasSum (fun j => f (k,j))
      ⟪cosineTerm (g*a) n k, cosineTail (g*b) n⟫_ℝ :=
    (innerSL ℝ (cosineTerm (g*a) n k)).hasSum (hasSum_cosineTerm (Nat.mul_pos hg hb) n)
  have hp := hc.prod_fiberwise hrow
  have hh : HasSum (fun k => ⟪cosineTerm (g*a) n k, cosineTail (g*b) n⟫_ℝ)
      ⟪cosineTail (g*a) n, cosineTail (g*b) n⟫_ℝ :=
    (innerSLFlip ℝ (cosineTail (g*b) n)).hasSum (hasSum_cosineTerm (Nat.mul_pos hg ha) n)
  exact hh.unique hp


theorem inner_cosineTail {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    let g := a.gcd b
    let A := a/g
    let B := b/g
    ⟪cosineTail a n, cosineTail b n⟫_ℝ =
      1/(2*(A:ℝ)*(B:ℝ)) * tail (n / min A B + 1) := by
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hA : 0 < a/g := Nat.div_pos (Nat.gcd_le_left b ha) hg
  have hB : 0 < b/g := Nat.div_pos (Nat.gcd_le_right a hb) hg
  have hc : (a/g).Coprime (b/g) := Nat.coprime_div_gcd_div_gcd hg
  simpa only [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right a b), g] using
      inner_cosineTail_mul_coprime hg hA hB hc n

theorem norm_cosineTail_sq {a : ℕ} (ha : 0 < a) (n : ℕ) :
    ‖cosineTail a n‖^2 = tail (n+1) / 2 := by
  have h := inner_cosineTail_mul_coprime (g := a) (a := 1) (b := 1)
    ha (by decide) (by decide) (by decide) n
  simp only [mul_one, Nat.cast_one, Nat.min_self, Nat.div_one, real_inner_self_eq_norm_sq] at h
  rw [h]
  ring

#print axioms inner_cosineTail_mul_coprime
#print axioms inner_cosineTail
#print axioms norm_cosineTail_sq
end SineSquareTail
