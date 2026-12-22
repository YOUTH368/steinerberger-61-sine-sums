/- SPDX-License-Identifier: MIT -/
import SquareGridMeasure
import SquareRational
import CenteredSecondJoined
set_option warningAsError true
noncomputable section
open MeasureTheory Filter

namespace SineSquareTail

theorem squareGridMeasure_coeff_atom (p q : ℕ) (hq : 0 < q)
    (hp : p < q) (hcop : q.Coprime p) :
    (squareGridMeasure coeff).real {((p:ℝ)/(q:ℝ))} = SineSquareRational.weightSum (q:ℝ) := by
  classical
  have hc (k : ℕ) : 0 ≤ coeff k := by
    unfold coeff
    have hk : 0 ≤ (k:ℝ) := by positivity
    have hd : 0 < 4*((k:ℝ)+1)^2-1 := by nlinarith
    positivity
  rw [squareGridMeasure_rational_atom coeff hc coeff_hasSum.summable p q hq hp hcop]
  let e : ℕ×ℕ → ℕ×ℕ := fun z => (q*(z.1+1)-1,q*(z.2+1)-1)
  have he1 (z : ℕ×ℕ) : (e z).1+1=q*(z.1+1) := by
    dsimp [e]
    have h := Nat.mul_pos hq (Nat.succ_pos z.1)
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt h)
  have he2 (z : ℕ×ℕ) : (e z).2+1=q*(z.2+1) := by
    dsimp [e]
    have h := Nat.mul_pos hq (Nat.succ_pos z.2)
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt h)
  have hi : Function.Injective e := by
    intro a b hab
    have h1 := congrArg (fun z : ℕ×ℕ => z.1+1) hab
    have h2 := congrArg (fun z : ℕ×ℕ => z.2+1) hab
    rw [he1,he1] at h1
    rw [he2,he2] at h2
    have h1' := Nat.eq_of_mul_eq_mul_left hq h1
    have h2' := Nat.eq_of_mul_eq_mul_left hq h2
    exact Prod.ext (by omega) (by omega)
  let f : ℕ×ℕ → ℝ := fun z => if q ∣ z.1+1 ∧ q ∣ z.2+1 then squareGridWeight coeff z else 0
  have hsup : Function.support f ⊆ Set.range e := by
    intro z hz
    have hdiv : q ∣ z.1+1 ∧ q ∣ z.2+1 := by
      by_contra hn
      exact hz (if_neg hn)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hdiv
    have ha0 : 0<a := by
      by_contra! h
      have hz : a=0 := by omega
      simp [hz] at ha
    have hb0 : 0<b := by
      by_contra! h
      have hz : b=0 := by omega
      simp [hz] at hb
    refine ⟨(a-1,b-1),Prod.ext ?_ ?_⟩
    · dsimp [e]
      rw [show a-1+1=a by omega,←ha]
      omega
    · dsimp [e]
      rw [show b-1+1=b by omega,←hb]
      omega
  change (∑' z, f z) = _
  rw [← hi.tsum_eq hsup]
  unfold SineSquareRational.weightSum
  apply tsum_congr
  intro z
  have hd : q ∣ (e z).1+1 ∧ q ∣ (e z).2+1 := by rw [he1,he2]; simp
  rw [show f (e z) = squareGridWeight coeff (e z) from if_pos hd]
  unfold squareGridWeight coeff SineSquareRational.weightTerm SineSquareRational.coeff
  have h1 : ((e z).1:ℝ)+1=(q:ℝ)*((z.1:ℝ)+1) := by exact_mod_cast he1 z
  have h2 : ((e z).2:ℝ)+1=(q:ℝ)*((z.2:ℝ)+1) := by exact_mod_cast he2 z
  rw [h1,h2]

theorem squareGridMeasure_coeff_atom_bounds (p q : ℕ) (hq : 0 < q)
    (hp : p < q) (hcop : q.Coprime p) :
    let B := (squareGridMeasure coeff).real {((p:ℝ)/(q:ℝ))}
    SineSquareRational.leadSum ≤ (q:ℝ)^5*B ∧
      (q:ℝ)^5*B ≤ SineSquareRational.factor (q:ℝ)^2*SineSquareRational.leadSum := by
  dsimp only
  rw [squareGridMeasure_coeff_atom p q hq hp hcop]
  exact SineSquareRational.infinite_weight_bounds (by exact_mod_cast hq)

theorem squareGridMeasure_coeff_atom_pos (p q : ℕ) (hq : 0 < q)
    (hp : p < q) (hcop : q.Coprime p) :
    0 < (squareGridMeasure coeff).real {((p:ℝ)/(q:ℝ))} := by
  have h := (squareGridMeasure_coeff_atom_bounds p q hq hp hcop).1
  have hp' := SineSquareRational.leadSum_pos.trans_le h
  exact pos_of_mul_pos_right hp' (by positivity : 0 ≤ (q:ℝ)^5)

private theorem factor_square_bound {x : ℝ} (hx : 1 ≤ x) :
    SineSquareRational.factor x^2 ≤ 1+1/x^2 := by
  have hx0 : 0 < x := by linarith
  have hx2 : 1 ≤ x^2 := by nlinarith
  let a := 1/(4*x^2-1)
  have ha0 : 0 ≤ a := by dsimp [a]; exact div_nonneg (by norm_num) (by linarith)
  have ha : a ≤ 1/(3*x^2) := by
    dsimp [a]
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have ha1 : a ≤ 1/3 := ha.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have ha2 : a^2 ≤ a/3 := by nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
  have ha3 : 3*a ≤ 1/x^2 := by
    calc
      _ ≤ 3*(1/(3*x^2)) := mul_le_mul_of_nonneg_left ha (by norm_num)
      _ = _ := by ring
  unfold SineSquareRational.factor
  change (1+a)^2 ≤ 1+1/x^2
  nlinarith

theorem squareGridMeasure_coeff_atom_scaled_error (p q : ℕ) (hq : 0 < q)
    (hp : p < q) (hcop : q.Coprime p) :
    let B := (squareGridMeasure coeff).real {((p:ℝ)/(q:ℝ))}
    0 ≤ (q:ℝ)^5*B - SineSquareRational.leadSum ∧
      (q:ℝ)^5*B - SineSquareRational.leadSum ≤ SineSquareRational.leadSum/(q:ℝ)^2 := by
  dsimp only
  obtain ⟨hl,hu⟩ := squareGridMeasure_coeff_atom_bounds p q hq hp hcop
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hbound := mul_le_mul_of_nonneg_right (factor_square_bound hq') SineSquareRational.leadSum_pos.le
  refine ⟨sub_nonneg.mpr hl, ?_⟩
  calc
    _ ≤ (1+1/(q:ℝ)^2)*SineSquareRational.leadSum-SineSquareRational.leadSum := sub_le_sub_right (hu.trans hbound) _
    _ = _ := by ring

#print axioms squareGridMeasure_coeff_atom
#print axioms squareGridMeasure_coeff_atom_bounds
#print axioms squareGridMeasure_coeff_atom_pos
#print axioms squareGridMeasure_coeff_atom_scaled_error
end SineSquareTail
