/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFixedFraction
set_option warningAsError true
noncomputable section
open Finset
namespace NormalizedQuarticGap

/-- Homogeneous Horner accumulation with exact integer numerator and current
power of the numerator base; unlike scaled interval recurrence it performs
no intermediate division and rounds only once at the end. -/
def homHornerState (n d : ℤ) (c : ℕ → ℤ) : ℕ → ℤ × ℤ
  | 0 => ⟨c 0, 1⟩
  | k+1 =>
    let prev := homHornerState n d c k
    let pn := prev.2*n
    ⟨prev.1*d+c (k+1)*pn, pn⟩

theorem homHornerState_pow (n d : ℤ) (c : ℕ → ℤ) (k : ℕ) :
    (homHornerState n d c k).2 = n^k := by
  induction k with
  | zero => simp [homHornerState]
  | succ k ih =>
    change (homHornerState n d c k).2*n = n^(k+1)
    rw [ih,pow_succ]

theorem homHornerState_value (n d : ℤ) (hd : d ≠ 0) (c : ℕ → ℤ) (k : ℕ) :
    (((homHornerState n d c k).1:ℤ):ℝ)/(d:ℝ)^k =
      ∑ i∈range (k+1), (c i:ℝ)*((n:ℝ)/(d:ℝ))^i := by
  induction k with
  | zero => norm_num [homHornerState]
  | succ k ih =>
    have hdR : (d:ℝ)≠0 := by exact_mod_cast hd
    have hp : (((homHornerState n d c k).2:ℤ):ℝ) = (n:ℝ)^k := by
      exact_mod_cast homHornerState_pow n d c k
    calc
      _ = ((((homHornerState n d c k).1:ℤ):ℝ)*(d:ℝ)+(c (k+1):ℝ)*((n:ℝ)^k*(n:ℝ)))/(d:ℝ)^(k+1) := by
        change (((homHornerState n d c k).1*d+c (k+1)*((homHornerState n d c k).2*n):ℤ):ℝ)/(d:ℝ)^(k+1) = _
        push_cast
        rw [hp]
      _ = (((homHornerState n d c k).1:ℤ):ℝ)/(d:ℝ)^k +
          (c (k+1):ℝ)*((n:ℝ)/(d:ℝ))^(k+1) := by
        rw [div_pow,pow_succ (n:ℝ),pow_succ (d:ℝ)]
        field_simp [hdR]
      _ = _ := by rw [sum_range_succ _ (k+1), ih]

/-- Certified one-round outward integer enclosure of an exact polynomial
with common coefficient denominator Q, scaled by a/b. -/
def homHornerFixedScaled (D Q n d : ℤ) (c : ℕ → ℤ) (k : ℕ) (a b : ℤ) : FixedEnclosure :=
  FixedEnclosure.ofFraction D (a*(homHornerState n d c k).1) (b*Q*d^k)

theorem homHornerFixedScaled_contains (D Q n d : ℤ) (c : ℕ → ℤ) (k : ℕ) (a b : ℤ)
    (hD : 0<D) (hQ : 0<Q) (hd : 0<d) (hb : 0<b) :
    (homHornerFixedScaled D Q n d c k a b).contains D
      ((a:ℝ)/(b:ℝ)*( (∑ i∈range (k+1),(c i:ℝ)*((n:ℝ)/(d:ℝ))^i)/(Q:ℝ))) := by
  have hqR : (Q:ℝ)≠0 := by exact_mod_cast hQ.ne'
  have hdR : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  have hbR : (b:ℝ)≠0 := by exact_mod_cast hb.ne'
  have h := fixedFraction_contains D (a*(homHornerState n d c k).1) (b*Q*d^k)
    hD (by positivity)
  have he : ((a*(homHornerState n d c k).1:ℤ):ℝ)/((b*Q*d^k:ℤ):ℝ) =
      (a:ℝ)/(b:ℝ)*((((homHornerState n d c k).1:ℤ):ℝ)/(d:ℝ)^k/(Q:ℝ)) := by
    push_cast
    field_simp [hqR,hdR,hbR]
  rw [he,homHornerState_value n d hd.ne' c k] at h
  exact h

#print axioms homHornerState_value
#print axioms homHornerFixedScaled_contains
end NormalizedQuarticGap
