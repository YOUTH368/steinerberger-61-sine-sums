/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerCoefficients
import NormalizedQuarticCorrectionPolynomial
import NormalizedQuarticFixedPolynomial
set_option warningAsError true
noncomputable section
open Finset
namespace NormalizedQuarticGap


/-- Exact correction polynomial represented over its common integer
coefficient denominator; coefficient zero is included in the Horner loop. -/
theorem correctionHorner_rewrite (x : ℝ) :
    (∑ i∈range 32,(correctionHornerCoeff i:ℝ)*(x^2)^i)/(correctionHornerQ:ℝ) =
      correctionPolynomial x 31 := by
  rw [Finset.sum_div,Finset.sum_range_succ']
  simp only [correctionHornerCoeff_zero,Int.cast_zero,zero_mul,zero_div,add_zero]
  unfold correctionPolynomial
  apply Finset.sum_congr rfl
  intro i hi
  have hc := correctionHornerCoeff_real i (Finset.mem_range.mp hi)
  calc
    _ = ((correctionHornerCoeff (i+1):ℝ)/(correctionHornerQ:ℝ))*(x^2)^(i+1) := by ring
    _ = _ := by rw [hc,←pow_mul]; ring

def fixedCorrectionHorner (n d : ℤ) : FixedEnclosure :=
  homHornerFixedScaled fixedLogD correctionHornerQ (n*n) (d*d) correctionHornerCoeff 31 1 1

theorem fixedCorrectionHorner_contains (n d : ℤ) (hd : 0<d) :
    (fixedCorrectionHorner n d).contains fixedLogD (correctionPolynomial ((n:ℝ)/(d:ℝ)) 31) := by
  have h := homHornerFixedScaled_contains fixedLogD correctionHornerQ (n*n) (d*d)
    correctionHornerCoeff 31 1 1 (by norm_num [fixedLogD]) correctionHornerQ_pos (by positivity) (by decide)
  have he : (((n*n:ℤ):ℝ)/((d*d:ℤ):ℝ)) = ((n:ℝ)/(d:ℝ))^2 := by
    push_cast
    rw [div_pow,pow_two,pow_two]
  rw [he,correctionHorner_rewrite] at h
  simpa only [fixedCorrectionHorner,Int.cast_one,div_one,one_mul] using h

#print axioms fixedCorrectionHorner_contains


/-- Odd atanh series evaluated as r times a polynomial in r². Their integer
coefficient common denominator gives exact rational evaluation. -/
theorem logHorner_rewrite (u : ℝ) :
    ((u-1)/(u+1))*((∑ i∈range 16,(logHornerCoeff i:ℝ)*(((u-1)/(u+1))^2)^i)/(logHornerQ:ℝ)) =
      logUnitPolynomial u := by
  rw [Finset.sum_div,Finset.mul_sum]
  unfold logUnitPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hc := logHornerCoeff_real i (Finset.mem_range.mp hi)
  let r := (u-1)/(u+1)
  change r*((logHornerCoeff i:ℝ)*(r^2)^i/(logHornerQ:ℝ)) = 2*(r^(2*i+1)/(2*(i:ℝ)+1))
  have hp : r*(r^2)^i = r^(2*i+1) := by
    rw [←pow_mul,pow_succ r (2*i)]
    ring
  calc
    _ = ((logHornerCoeff i:ℝ)/(logHornerQ:ℝ))*(r*(r^2)^i) := by ring
    _ = _ := by rw [hc,hp]; ring

def fixedLogUnitHorner (n d : ℤ) : FixedEnclosure :=
  homHornerFixedScaled fixedLogD logHornerQ ((n-d)^2) ((n+d)^2) logHornerCoeff 15 (n-d) (n+d)

theorem fixedLogUnitHorner_contains (n d : ℤ) (hn : 0<n) (hd : 0<d) :
    (fixedLogUnitHorner n d).contains fixedLogD (logUnitPolynomial ((n:ℝ)/(d:ℝ))) := by
  have h := homHornerFixedScaled_contains fixedLogD logHornerQ ((n-d)^2) ((n+d)^2)
    logHornerCoeff 15 (n-d) (n+d) (by norm_num [fixedLogD]) logHornerQ_pos (by positivity) (by omega)
  have hnd : ((n:ℝ)+(d:ℝ))≠0 := by positivity
  have hdR : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  have he : ((((n-d)^2:ℤ):ℝ)/(((n+d)^2:ℤ):ℝ)) = (((n:ℝ)-(d:ℝ))/((n:ℝ)+(d:ℝ)))^2 := by
    push_cast
    rw [div_pow]
  have hu : (((n:ℝ)-(d:ℝ))/((n:ℝ)+(d:ℝ))) = (((n:ℝ)/(d:ℝ))-1)/(((n:ℝ)/(d:ℝ))+1) := by
    field_simp [hnd,hdR]
  have he0 : (((n-d:ℤ):ℝ)/((n+d:ℤ):ℝ)) = (((n:ℝ)-(d:ℝ))/((n:ℝ)+(d:ℝ))) := by push_cast; rfl
  rw [he0,he,hu,logHorner_rewrite] at h
  exact h

def fixedLogDyadicHorner (n d j : ℤ) : FixedEnclosure :=
  ((fixedLogUnitHorner n d).add ((fixedLogUnitHorner 2 1).scale fixedLogD j 1)).widen (1+(j.natAbs:ℤ))

theorem fixedLogDyadicHorner_contains (n d j : ℤ) (hd:0<d) (hn:0<n)
    (hu: 1≤(n:ℝ)/(d:ℝ)) (hu2:(n:ℝ)/(d:ℝ)≤2) :
    (fixedLogDyadicHorner n d j).contains fixedLogD (Real.log ((2:ℝ)^j*((n:ℝ)/(d:ℝ)))) := by
  let u : ℝ := (n:ℝ)/(d:ℝ)
  let H := (fixedLogUnitHorner n d).add ((fixedLogUnitHorner 2 1).scale fixedLogD j 1)
  have h2:=fixedLogUnitHorner_contains 2 1 (by decide) (by decide)
  norm_num at h2
  have hD : 0<fixedLogD := by norm_num [fixedLogD]
  have hscale:=fixedScale_contains fixedLogD j 1 _ _ hD (by decide) h2
  norm_num at hscale
  have ha:=fixedAdd_contains fixedLogD _ _ (logUnitPolynomial u) _ (fixedLogUnitHorner_contains n d hn hd) hscale
  have he : H.contains fixedLogD (logUnitPolynomial u+(j:ℝ)*logUnitPolynomial 2) := by
    unfold H
    simpa [mul_comm] using ha
  apply fixedWiden_contains fixedLogD _ H _ _ hD he
  have h := logDyadicPolynomial_bounds ((2:ℝ)^j*u) u j hu hu2 rfl
  convert h using 1
  · norm_num [u,fixedLogD]

#print axioms fixedLogUnitHorner_contains
#print axioms fixedLogDyadicHorner_contains
end NormalizedQuarticGap
