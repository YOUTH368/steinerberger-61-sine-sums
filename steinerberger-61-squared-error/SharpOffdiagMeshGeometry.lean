/- SPDX-License-Identifier: MIT -/
import SharpPairPointwise
set_option warningAsError true
noncomputable section
open Set
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail

/-- On the right half of a uniform mesh with spacing 1/(ab), the
a-grid either has its integer root at the mesh center or all its roots
stay at least 1/(2b) away in the scaled a-coordinate. -/
theorem mesh_one_mode_gap (a b j : ℕ) (ha : 0<a) (hb : 0<b)
    (x : ℝ) (hx₁ : (j:ℝ)/((a:ℝ)*b)≤x)
    (hx₂ : x≤(j:ℝ)/((a:ℝ)*b)+1/(2*(a:ℝ)*b)) :
    (b∣j → circleGap ((a:ℝ)*x)=(a:ℝ)*(x-(j:ℝ)/((a:ℝ)*b))) ∧
    (¬b∣j → 1/(2*(b:ℝ))≤circleGap ((a:ℝ)*x)) := by
  have haR : 0<(a:ℝ) := by positivity
  have hbR : 0<(b:ℝ) := by positivity
  let y := (a:ℝ)*x
  let z := (j:ℝ)/(b:ℝ)
  have hyz : z≤y := by
    calc
      z = (a:ℝ)*((j:ℝ)/((a:ℝ)*b)) := by dsimp [z]; field_simp
      _ ≤ y := mul_le_mul_of_nonneg_left hx₁ haR.le
  have hyz2 : y≤z+1/(2*(b:ℝ)) := by
    calc
      y ≤ (a:ℝ)*((j:ℝ)/((a:ℝ)*b)+1/(2*(a:ℝ)*b)) :=
        mul_le_mul_of_nonneg_left hx₂ haR.le
      _ = z+1/(2*(b:ℝ)) := by dsimp [z]; field_simp
  have hsmall : 1/(2*(b:ℝ))≤1/2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have hb1 : (1:ℝ)≤b := by exact_mod_cast hb
    linarith
  constructor
  · rintro ⟨k,hk⟩
    have hz : z=(k:ℝ) := by
      unfold z
      rw [hk,Nat.cast_mul]
      field_simp
    have hnear : circleGap y=y-(k:ℝ) := by
      have h0 : 0≤y-(k:ℝ) := by linarith
      have h1 : y-(k:ℝ)≤1/2 := by linarith
      calc
        circleGap y = circleGap ((y-(k:ℝ))+(k:ℤ)) := by congr 1; push_cast; ring
        _ = y-(k:ℝ) := by
          unfold circleGap
          rw [Int.fract_add_intCast,Int.fract_eq_self.2 ⟨h0,by linarith⟩]
          exact min_eq_left (by linarith)
    change circleGap y=_
    rw [hnear,← hz]
    unfold y z
    field_simp
  · intro hnd
    obtain ⟨k,hk⟩ := circleGap_nearest_int y
    have hkne : k*(b:ℤ)≠(j:ℤ) := by
      intro hh
      have hd : (b:ℤ)∣(j:ℤ) := ⟨k,by rw [← hh,mul_comm]⟩
      exact hnd (by exact_mod_cast hd)
    have hB : (b:ℝ)≥1 := by exact_mod_cast hb
    have hdist : 1/(b:ℝ)≤|z-(k:ℝ)| := by
      have hgap : (1:ℝ)≤|(j:ℝ)-(k:ℝ)*(b:ℝ)| := by
        rcases lt_or_gt_of_ne hkne with hh|hh
        · have ht : (k:ℝ)*(b:ℝ)+1≤(j:ℝ) := by exact_mod_cast (show k*(b:ℤ)+1≤(j:ℤ) by omega)
          rw [abs_of_nonneg (by linarith)]
          linarith
        · have ht : (j:ℝ)+1≤(k:ℝ)*(b:ℝ) := by exact_mod_cast (show (j:ℤ)+1≤k*(b:ℤ) by omega)
          rw [abs_of_nonpos (by linarith)]
          linarith
      unfold z
      rw [show (j:ℝ)/(b:ℝ)-(k:ℝ)=((j:ℝ)-(k:ℝ)*(b:ℝ))/(b:ℝ) by field_simp,
        abs_div,abs_of_pos hbR]
      exact div_le_div_of_nonneg_right hgap hbR.le
    have htri := abs_add_le (z-y) (y-(k:ℝ))
    rw [show z-y+(y-(k:ℝ))=z-(k:ℝ) by ring,
      abs_of_nonpos (by linarith : z-y≤0)] at htri
    change _≤circleGap y
    rw [hk]
    have he : 1/(b:ℝ)=2*(1/(2*(b:ℝ))) := by ring
    linarith
#print axioms mesh_one_mode_gap
end SineSharpLower
