/- SPDX-License-Identifier: MIT -/
import ShiftedGridArithmetic
import ShiftGridBounds

namespace SineSquareTail

theorem progression_start (f0 F L : ℤ) (hL : 0 < L) :
    ∃ a : ℤ, F < a ∧ a ≤ F+L ∧
      (∀ f : ℤ, (F < f ∧ ∃ z : ℤ, f=f0+L*z) ↔
        ∃ k : ℕ, f=a+L*(k:ℤ)) := by
  let d := f0-F-1
  let a := F+1+d%L
  have hd0 := Int.emod_nonneg d hL.ne'
  have hd1 := Int.emod_lt_of_pos d hL
  have ha0 : F < a := by dsimp [a]; omega
  have ha1 : a ≤ F+L := by dsimp [a]; omega
  have heq : a=f0-L*(d/L) := by dsimp [a]; rw [Int.emod_def]; dsimp [d]; ring
  refine ⟨a,ha0,ha1,fun f => ?_⟩
  constructor
  · rintro ⟨hf,z,hz⟩
    let w := z+d/L
    have hw : f=a+L*w := by rw [hz, heq]; dsimp [w]; ring
    have hwn : 0 ≤ w := by
      by_contra! h
      have h' : w ≤ -1 := by omega
      have hmul := mul_le_mul_of_nonneg_left h' hL.le
      linarith
    exact ⟨w.toNat,by rw [Int.toNat_of_nonneg hwn]; exact hw⟩
  · rintro ⟨k, rfl⟩
    refine ⟨?_, ⟨(k:ℤ)-d/L, ?_⟩⟩
    · have hkn : (0:ℤ) ≤ k := by positivity
      have hmul := mul_nonneg hL.le hkn
      linarith
    · rw [heq]; ring

theorem shifted_grid_start (m l : ℤ) (hm : 0 < m) (hl : 0 < l) (h F : ℤ)
    (hdiv : (Int.gcd m l : ℤ) ∣ h) :
    ∃ a : ℤ, F < a ∧ a ≤ F+(Int.lcm m l : ℤ) ∧
      (∀ f : ℤ, (m ∣ f ∧ l ∣ f-h ∧ F < f) ↔ ∃ k : ℕ, f=a+(Int.lcm m l : ℤ)*(k:ℤ)) := by
  obtain ⟨k,j,hkj⟩ := (shifted_frequency_exists m l h).2 hdiv
  let f0 := m*k
  have hm0 : m ∣ f0 := ⟨k,rfl⟩
  have hl0 : l ∣ f0-h := ⟨j,by dsimp [f0]; linarith⟩
  have hL : (0:ℤ) < Int.lcm m l := by exact_mod_cast Int.lcm_pos hm.ne' hl.ne'
  obtain ⟨a,ha0,ha1,heq⟩ := progression_start f0 F _ hL
  refine ⟨a,ha0,ha1,fun f => ?_⟩
  rw [← heq]
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact ⟨h3,(shifted_grid_class hm0 hl0).1 ⟨h1,h2⟩⟩
  · rintro ⟨h1,h2⟩
    exact ⟨(shifted_grid_class hm0 hl0).2 h2 |>.1,(shifted_grid_class hm0 hl0).2 h2 |>.2,h1⟩

/-- Exact parametrization of every shifted resonance pair above the cutoff. -/
theorem shifted_pair_enumeration (m l : ℕ) (hm : 0 < m) (hl : 0 < l)
    (h : ℤ) (n : ℕ) (hdiv : (Int.gcd m l : ℤ) ∣ h) :
    let F : ℤ := max ((m:ℤ)*n) ((l:ℤ)*n+h)
    ∃ a : ℤ, F < a ∧ a ≤ F+(Int.lcm m l : ℤ) ∧
      ∃ e : ℕ → ℕ × ℕ, Function.Injective e ∧
        (∀ k, ((m:ℤ)*((e k).1+n+1) = a+(Int.lcm m l : ℤ)*k) ∧
          ((l:ℤ)*((e k).2+n+1) = a+(Int.lcm m l : ℤ)*k-h)) ∧
        (∀ p : ℕ × ℕ, ((m:ℤ)*(p.1+n+1)-(l:ℤ)*(p.2+n+1) = h) ↔ p ∈ Set.range e) := by
  dsimp
  let F : ℤ := max ((m:ℤ)*n) ((l:ℤ)*n+h)
  let L : ℤ := Int.lcm m l
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  have hl' : (0:ℤ) < l := by exact_mod_cast hl
  have hL : 0 < L := by dsimp [L]; exact_mod_cast Int.lcm_pos hm'.ne' hl'.ne'
  obtain ⟨a,ha0,ha1,hgrid⟩ := shifted_grid_start m l hm' hl' h F hdiv
  have hpair (k : ℕ) : ∃ x y : ℕ, (m:ℤ)*(x+n+1)=a+L*k ∧ (l:ℤ)*(y+n+1)=a+L*k-h := by
    have ht := (hgrid (a+L*k)).2 ⟨k,rfl⟩
    obtain ⟨x,y,hx,hy,hxx,hyy⟩ := (shifted_grid_cutoff hm' hl' h n (a+L*k)).2 ht
    let x' := (x-(n:ℤ)-1).toNat
    let y' := (y-(n:ℤ)-1).toNat
    have hx' : (x':ℤ) = x-(n:ℤ)-1 := Int.toNat_of_nonneg (by omega)
    have hy' : (y':ℤ) = y-(n:ℤ)-1 := Int.toNat_of_nonneg (by omega)
    refine ⟨x', y', ?_, ?_⟩
    · rw [hx', show x-(n:ℤ)-1+n+1=x by ring]; exact hxx.symm
    · rw [hy', show y-(n:ℤ)-1+n+1=y by ring]; exact hyy.symm
  choose x y hxy hyy using hpair
  let e : ℕ → ℕ×ℕ := fun k => (x k,y k)
  refine ⟨a,ha0,ha1,e,?_,fun k => ⟨hxy k,hyy k⟩,fun p => ?_⟩
  · intro k j hkj
    have hx := congrArg Prod.fst hkj
    change x k = x j at hx
    have hk := hxy k
    have hj := hxy j
    rw [hx] at hk
    have he : L*(k:ℤ)=L*(j:ℤ) := by linarith
    have he' : (k:ℤ)=(j:ℤ) := mul_left_cancel₀ hL.ne' he
    exact_mod_cast he'
  · constructor
    · intro hp
      let f := (m:ℤ)*(p.1+n+1)
      have ht : (m:ℤ) ∣ f ∧ (l:ℤ) ∣ f-h ∧ F < f := by
        refine (shifted_grid_cutoff hm' hl' h n f).1 ⟨p.1+n+1,p.2+n+1,by omega,by omega,rfl,?_⟩
        dsimp [f]
        omega
      obtain ⟨k,hk⟩ := (hgrid f).1 ht
      have hxx := hxy k
      have hyy' := hyy k
      rw [← hk] at hxx hyy'
      have hxe : (m:ℤ)*((x k:ℤ)+n+1)=(m:ℤ)*(p.1+n+1) := hxx
      have hye : (l:ℤ)*((y k:ℤ)+n+1)=(l:ℤ)*(p.2+n+1) := by
        dsimp [f] at hyy'
        omega
      have he1 := mul_left_cancel₀ hm'.ne' hxe
      have he2 := mul_left_cancel₀ hl'.ne' hye
      exact ⟨k,Prod.ext (by dsimp [e]; omega) (by dsimp [e]; omega)⟩
    · rintro ⟨k,rfl⟩
      change (m:ℤ)*((x k:ℤ)+n+1)-(l:ℤ)*((y k:ℤ)+n+1)=h
      rw [hxy k, hyy k]
      ring
noncomputable def shiftedPairTerm (m l n : ℕ) (h : ℤ) (p : ℕ×ℕ) : ℝ :=
  if (m:ℤ)*(p.1+n+1)-(l:ℤ)*(p.2+n+1)=h
  then 1/(((p.1:ℝ)+n+1)*((p.2:ℝ)+n+1)) else 0

set_option maxHeartbeats 1500000 in
/-- Uniform scaled error for one shifted resonance double sum. -/
theorem shifted_pair_sum_error (m l n : ℕ) (hm : 0 < m) (hl : 0 < l)
    (hn : 0 < n) (h : ℤ) (hh : 2*|h| ≤ (n:ℤ)) :
    Summable (shiftedPairTerm m l n h) ∧
    |(n:ℝ)*(∑' k : ℕ, ∑' j : ℕ, shiftedPairTerm m l n h (k,j)) -
      (if (Int.gcd m l : ℤ) ∣ h then (Int.gcd m l : ℝ)/max (m:ℝ) l else 0)| ≤
      (8+6*|(h:ℝ)|)/(n:ℝ) := by
  classical
  by_cases hd : (Int.gcd m l : ℤ) ∣ h
  · obtain ⟨a,ha0,ha1,e,he,hfreq,hrange⟩ :=
      shifted_pair_enumeration m l hm hl h n hd
    let F : ℤ := max ((m:ℤ)*n) ((l:ℤ)*n+h)
    let L : ℕ := Int.lcm m l
    let g : ℕ := Int.gcd m l
    let M : ℝ := max (m:ℝ) l
    let P : ℝ := (m:ℝ)*l
    let q : ℕ → ℝ := fun k => 1/(((a:ℝ)+L*k)*((a:ℝ)+L*k-(h:ℝ)))
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    have hl0 : (0:ℝ) < l := by exact_mod_cast hl
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hl1 : (1:ℝ) ≤ l := by exact_mod_cast hl
    have hM : 1 ≤ M := hm1.trans (le_max_left _ _)
    have hmz : (0:ℤ) < m := by exact_mod_cast hm
    have hlz : (0:ℤ) < l := by exact_mod_cast hl
    have hg : (0:ℝ) < g := by dsimp [g]; exact_mod_cast Int.gcd_pos_of_ne_zero_left (l:ℤ) hmz.ne'
    have hgM : (g:ℝ) ≤ M := by
      have hgm : (g:ℝ) ≤ m := by dsimp [g]; exact_mod_cast Int.gcd_le_left (l:ℤ) hmz
      exact hgm.trans (le_max_left _ _)
    have hL : (0:ℝ) < L := by dsimp [L]; exact_mod_cast Int.lcm_pos hmz.ne' hlz.ne'
    have hP : P=(L:ℝ)*g := by
      have h1 : L*g=m*l := by
        dsimp only [L,g]
        rw [Nat.mul_comm, Int.gcd_mul_lcm]
        rfl
      change (m:ℝ)*l=(L:ℝ)*g
      exact_mod_cast h1.symm
    have hPM : P ≤ M^2 := by
      rw [pow_two]
      exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hl0.le (by linarith)
    have hFcast : (F:ℝ)=max ((m:ℝ)*n) ((l:ℝ)*n+h) := by dsimp [F]; push_cast; rfl
    have hFn : (n:ℝ) ≤ F := by
      rw [hFcast]
      exact (by nlinarith : (n:ℝ) ≤ (m:ℝ)*n).trans (le_max_left _ _)
    have hFs : |(F:ℝ)-M*n|≤|(h:ℝ)| := by
      rw [hFcast, show M*n=max ((m:ℝ)*n) ((l:ℝ)*n) by dsimp [M]; rw [max_mul_of_nonneg _ _ (by positivity)]]
      have hbound := abs_max_sub_max_le_max ((m:ℝ)*n) ((l:ℝ)*n+h) ((m:ℝ)*n) ((l:ℝ)*n)
      simpa using hbound
    have hh' : 2*|(h:ℝ)| ≤ n := by exact_mod_cast hh
    have hFa : (F:ℝ) ≤ a := by exact_mod_cast ha0.le
    have haL : (a:ℝ) ≤ (F:ℝ)+L := by exact_mod_cast ha1
    have hraw := ShiftGrid.shifted_grid_error F a L h (by linarith) hL hFa haL (hh'.trans hFn)
    have hpoint (k : ℕ) : shiftedPairTerm m l n h (e k) = P*q k := by
      unfold shiftedPairTerm
      rw [if_pos ((hrange (e k)).2 ⟨k,rfl⟩)]
      have h1 : (m:ℝ)*(((e k).1:ℝ)+n+1) = (a:ℝ)+L*k := by
        exact_mod_cast (hfreq k).1
      have h2 : (l:ℝ)*(((e k).2:ℝ)+n+1) = (a:ℝ)+L*k-(h:ℝ) := by
        exact_mod_cast (hfreq k).2
      dsimp [q,P]
      rw [←h2,←h1]
      field_simp
    have hzeros : ∀ p ∉ Set.range e, shiftedPairTerm m l n h p = 0 := by
      intro p hp
      exact if_neg (fun h => hp ((hrange p).1 h))
    have hsumq : Summable q := hraw.1
    have hsumE : Summable (shiftedPairTerm m l n h ∘ e) := by
      simpa only [Function.comp_def,hpoint] using hsumq.mul_left P
    have hsum : Summable (shiftedPairTerm m l n h) :=
      (he.summable_iff hzeros).1 hsumE
    have hreindex : (∑' k : ℕ, ∑' j : ℕ, shiftedPairTerm m l n h (k,j)) =
        P*∑' k, q k := by
      rw [← hsum.tsum_prod' (fun k => hsum.prod_factor k)]
      rw [← he.tsum_eq (show Function.support (shiftedPairTerm m l n h) ⊆ Set.range e from fun p hp =>
        by by_contra h; exact hp (hzeros p h))]
      simp_rw [hpoint,tsum_mul_left]
    refine ⟨hsum,?_⟩
    rw [if_pos hd,hreindex,←mul_assoc]
    exact ShiftGrid.scaled_shifted_grid_error n P M g F a L h hn1 hM hg hgM hL hP hPM hFn hFs hh' hFa haL
  · have hzero (p : ℕ×ℕ) : shiftedPairTerm m l n h p = 0 := by
      apply if_neg
      intro hp
      exact hd ((shifted_frequency_exists m l h).1 ⟨p.1+n+1,p.2+n+1,hp⟩)
    have hz : shiftedPairTerm m l n h = (0 : ℕ×ℕ → ℝ) := funext hzero
    rw [hz, if_neg hd]
    simp only [Pi.zero_apply, tsum_zero, mul_zero, sub_zero, abs_zero]
    exact ⟨summable_zero, by positivity⟩

#print axioms shifted_pair_sum_error
#print axioms shifted_pair_enumeration
#print axioms progression_start
#print axioms shifted_grid_start
end SineSquareTail
