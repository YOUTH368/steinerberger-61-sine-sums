/- SPDX-License-Identifier: MIT -/
import CosineTailMixed

set_option warningAsError true
noncomputable section
open scoped InnerProductSpace
namespace SineSquareTail

/-- The exact mixed Hilbert-space cosine tail covariance is bounded by its
gcd/max kernel, uniformly in every positive integer truncation parameter. -/
theorem scaled_cosineTail_inner_le_gcd {a b n : ℕ}
    (ha : 0<a) (hb : 0<b) (hn : 0<n) :
    0≤(n:ℝ)*⟪cosineTail a n,cosineTail b n⟫_ℝ ∧
    (n:ℝ)*⟪cosineTail a n,cosineTail b n⟫_ℝ≤
      (a.gcd b:ℝ)/(max a b:ℕ) := by
  let g := a.gcd b
  let A := a/g
  let B := b/g
  let H := min A B
  have hg : 0<g := Nat.gcd_pos_of_pos_left b ha
  have hA : 0<A := Nat.div_pos (Nat.gcd_le_left b ha) hg
  have hB : 0<B := Nat.div_pos (Nat.gcd_le_right a hb) hg
  have hH : 0<H := lt_min hA hB
  have hgR : 0<(g:ℝ) := by exact_mod_cast hg
  have hAR : 0<(A:ℝ) := by exact_mod_cast hA
  have hBR : 0<(B:ℝ) := by exact_mod_cast hB
  have hHR : 0<(H:ℝ) := by exact_mod_cast hH
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have he := inner_cosineTail ha hb n
  change ⟪cosineTail a n,cosineTail b n⟫_ℝ = 1/(2*(A:ℝ)*(B:ℝ))*tail (n/H+1) at he
  rw [he]
  let K := n/H+1
  have hK : 0<K := Nat.succ_pos _
  have hK0 : 0<(K:ℝ) := by exact_mod_cast hK
  have hK1 : 1≤(K:ℝ) := by exact_mod_cast hK
  have hcut : (n:ℝ)/(H:ℝ)≤(K:ℝ) := by
    apply (div_le_iff₀ hHR).2
    have h : n < K*H := by
      have hd := Nat.div_add_mod n H
      have hm := Nat.mod_lt n hH
      dsimp [K]
      rw [Nat.add_mul, one_mul, Nat.mul_comm (n/H) H]
      omega
    exact_mod_cast h.le
  have htail0 : 0≤tail K := by unfold tail; positivity
  have htail : tail K≤2/(K:ℝ) := by
    have hup := (tail_bounds hK).2
    have hkpow : (K:ℝ)≤(K:ℝ)^2 := by nlinarith
    have h := one_div_le_one_div_of_le hK0 hkpow
    calc
      tail K ≤ 1/(K:ℝ)+1/(K:ℝ)^2 := hup
      _ ≤ 1/(K:ℝ)+1/(K:ℝ) := add_le_add le_rfl h
      _ = 2/(K:ℝ) := by ring
  have htail' : tail K≤2/((n:ℝ)/(H:ℝ)) := htail.trans
    (div_le_div_of_nonneg_left (by norm_num) (div_pos hnR hHR) hcut)
  have hAB : (A:ℝ)*(B:ℝ)= (H:ℝ)*((max A B:ℕ):ℝ) := by
    unfold H
    rw [Nat.cast_min,Nat.cast_max]
    rcases le_total (A:ℝ) (B:ℝ) with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h]; ring
  have hmax : max A B*g=max a b := by
    have heA : A*g=a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
    have heB : B*g=b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
    rcases le_total A B with h|h
    · have hh := Nat.mul_le_mul_right g h
      rw [heA,heB] at hh
      rw [max_eq_right h,max_eq_right hh,heB]
    · have hh := Nat.mul_le_mul_right g h
      rw [heA,heB] at hh
      rw [max_eq_left h,max_eq_left hh,heA]
  have hmaxR : ((max A B:ℕ):ℝ)*(g:ℝ)=((max a b:ℕ):ℝ) := by exact_mod_cast hmax
  have hmax0 : 0<((max A B:ℕ):ℝ) := by
    exact_mod_cast (hA.trans_le (le_max_left A B))
  have habmax : 0<((max a b:ℕ):ℝ) := by
    exact_mod_cast (ha.trans_le (le_max_left a b))
  change 0≤(n:ℝ)*(1/(2*(A:ℝ)*(B:ℝ))*tail K) ∧
    (n:ℝ)*(1/(2*(A:ℝ)*(B:ℝ))*tail K)≤(g:ℝ)/((max a b:ℕ):ℝ)
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (n:ℝ)*(1/(2*(A:ℝ)*(B:ℝ))*(2/((n:ℝ)/(H:ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail' (by positivity)) hnR.le
    _ = (H:ℝ)/((A:ℝ)*(B:ℝ)) := by field_simp [hHR.ne',hnR.ne',hAR.ne',hBR.ne']
    _ = 1/((max A B:ℕ):ℝ) := by rw [hAB]; field_simp [hHR.ne',hmax0.ne']
    _ = _ := by rw [← hmaxR]; field_simp [hgR.ne',hmax0.ne']

#print axioms scaled_cosineTail_inner_le_gcd
end SineSquareTail
