/- SPDX-License-Identifier: MIT -/
import ActualSquareQuantitative
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.NumberTheory.ZetaValues

noncomputable section
open MeasureTheory AddCircle Filter
open scoped Topology Interval BigOperators
namespace SineSquareTail
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

def squareLiftR (f : C(SquareUnitCircle,ℂ)) (x : ℝ) : ℂ := f (x:SquareUnitCircle)

theorem squareLiftR_cont (f : C(SquareUnitCircle,ℂ)) : Continuous (squareLiftR f) :=
  f.continuous.comp (AddCircle.continuous_mk' _)

private theorem squareLiftR_end (f : C(SquareUnitCircle,ℂ)) : squareLiftR f 1 = squareLiftR f 0 := by
  exact congrArg f (by simp)

private theorem squareCoeff_eq_coeffOn (f : C(SquareUnitCircle,ℂ)) (m : ℤ) :
    fourierCoeff f m = fourierCoeffOn (by norm_num : (0:ℝ) < 1) (squareLiftR f) m := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0,fourierCoeffOn_eq_integral]
  simp [squareLiftR]

private theorem squareCoeff_step (f g : C(SquareUnitCircle,ℂ)) (m : ℤ) (hm : m ≠ 0)
    (hg : ∀ x : ℝ, HasDerivAt (squareLiftR f) (squareLiftR g x) x) :
    fourierCoeff f m = (2*(Real.pi:ℂ)*Complex.I*(m:ℂ))⁻¹ * fourierCoeff g m := by
  rw [squareCoeff_eq_coeffOn,squareCoeff_eq_coeffOn,
    fourierCoeffOn_of_hasDerivAt (by norm_num) hm (fun x _ => hg x)
      ((squareLiftR_cont g).intervalIntegrable 0 1)]
  rw [squareLiftR_end]
  norm_num

private theorem squareCoeff_norm_secondDeriv (f f1 f2 : C(SquareUnitCircle,ℂ)) (m : ℤ) (hm : m ≠ 0)
    (h1 : ∀ x : ℝ, HasDerivAt (squareLiftR f) (squareLiftR f1 x) x)
    (h2 : ∀ x : ℝ, HasDerivAt (squareLiftR f1) (squareLiftR f2 x) x) :
    ‖fourierCoeff f m‖ = ‖fourierCoeff f2 m‖ / (2*Real.pi*(m.natAbs:ℝ))^2 := by
  rw [squareCoeff_step f f1 m hm h1,squareCoeff_step f1 f2 m hm h2]
  have hnorm : ‖(2*(Real.pi:ℂ)*Complex.I*(m:ℂ))⁻¹‖ = (2*Real.pi*(m.natAbs:ℝ))⁻¹ := by
    rw [norm_inv,norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_intCast]
    norm_num [← Int.cast_abs]
  simp only [norm_mul,hnorm]
  rw [div_eq_mul_inv, ← inv_pow]
  ring

private theorem squareCoeff_parseval (f : C(SquareUnitCircle,ℂ)) :
    HasSum (fun h : ℤ => ‖fourierCoeff f h‖^2) (∫ x in (0:ℝ)..1, ‖squareLiftR f x‖^2) := by
  have hm : MemLp (squareLiftR f) 2 (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    MemLp.of_bound (squareLiftR_cont f).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  have h := hasSum_sq_fourierCoeffOn (by norm_num : (0:ℝ) < 1) hm
  simpa only [← squareCoeff_eq_coeffOn, sub_zero,inv_one,one_smul] using h

private theorem signed_inv_sq_sum :
    HasSum (fun m : ℤ => 1/((m.natAbs:ℝ)^2)) (Real.pi^2/3) := by
  have hp := hasSum_zeta_two
  have hs : Summable (fun m : ℤ => 1/((m.natAbs:ℝ)^2)) := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    exact ⟨by simp, by simp⟩
  have he : Function.Even (fun m : ℤ => 1/((m.natAbs:ℝ)^2)) := by intro m; simp
  have hT := tsum_int_eq_zero_add_two_mul_tsum_pnat he hs
  have hq : (∑' m : ℕ+, 1/((((m:ℕ):ℤ).natAbs:ℝ)^2)) = Real.pi^2/6 := by
    simp only [Int.natAbs_natCast]
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (1:ℝ)/(n:ℝ)^2)]
    have h := hp.summable.tsum_eq_zero_add
    rw [hp.tsum_eq] at h
    simpa using h.symm
  rw [hq] at hT
  have hT' : (∑' m : ℤ, 1/((m.natAbs:ℝ)^2)) = Real.pi^2/3 := by
    calc
      _ = 2*(Real.pi^2/6) := by simpa using hT
      _ = _ := by ring
  exact hT' ▸ hs.hasSum

private theorem square_cauchy_tsum {ι : Type*} (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hA : Summable fun i => a i ^ 2) (hB : Summable fun i => b i ^ 2) :
    Summable (fun i => a i*b i) ∧
    (∑' i, a i*b i) ≤ Real.sqrt ((∑' i, a i^2)*(∑' i, b i^2)) := by
  have hs := (hA.add hB).of_nonneg_of_le (fun i => mul_nonneg (ha i) (hb i)) (fun i => by
    have h := sq_nonneg (a i-b i)
    nlinarith)
  refine ⟨hs,hs.tsum_le_of_sum_le fun s => ?_⟩
  apply Real.le_sqrt_of_sq_le
  exact (Finset.sum_mul_sq_le_sq_mul_sq s a b).trans
    (mul_le_mul (hA.sum_le_tsum s (fun _ _ => sq_nonneg _))
      (hB.sum_le_tsum s (fun _ _ => sq_nonneg _)) (by positivity) (tsum_nonneg fun _ => sq_nonneg _))

theorem squareCoeff_weighted_C2 (f f1 f2 : C(SquareUnitCircle,ℂ))
    (h1 : ∀ x : ℝ, HasDerivAt (squareLiftR f) (squareLiftR f1 x) x)
    (h2 : ∀ x : ℝ, HasDerivAt (squareLiftR f1) (squareLiftR f2 x) x) :
    Summable (fun h : ℤ => ‖fourierCoeff f h‖*squareFourierWeight h) ∧
    (∑' h : ℤ, ‖fourierCoeff f h‖*squareFourierWeight h) ≤
      16*‖fourierCoeff f 0‖ +
        (7/Real.pi^2) * Real.sqrt ((∫ x in (0:ℝ)..1, ‖squareLiftR f2 x‖^2)*(Real.pi^2/3)) := by
  let b : ℤ → ℝ := fun m => ‖fourierCoeff f2 m‖
  let c : ℤ → ℝ := fun m => 1/(m.natAbs:ℝ)
  have hb : Summable (fun m : ℤ => b m^2) := (squareCoeff_parseval f2).summable
  have hc : Summable (fun m : ℤ => c m^2) := by
    simpa only [c,div_pow,one_pow] using signed_inv_sq_sum.summable
  have hprod := square_cauchy_tsum b c (fun _ => norm_nonneg _) (fun _ => by dsimp [c]; positivity) hb hc
  let A := 7/Real.pi^2
  let D : ℤ → ℝ := fun m => if m=0 then 16*‖fourierCoeff f 0‖ else 0
  have hD : Summable D := (hasSum_single 0 (fun m hm => if_neg hm) (f:=D)).summable
  have hmaj (m : ℤ) : ‖fourierCoeff f m‖*squareFourierWeight m ≤ D m + A*(b m*c m) := by
    by_cases hm : m=0
    · subst m; simp [D,squareFourierWeight,c,mul_comm]
    · have hM : (1:ℝ) ≤ m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
      have hM0 : 0 < (m.natAbs:ℝ) := by linarith
      have he := squareCoeff_norm_secondDeriv f f1 f2 m hm h1 h2
      rw [he]
      dsimp [D,A,b,c]
      rw [if_neg hm]
      rw [zero_add]
      calc
        _ ≤ (‖fourierCoeff f2 m‖ / (2*Real.pi*(m.natAbs:ℝ))^2) * (28*(m.natAbs:ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          unfold squareFourierWeight
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          linarith
        _ = _ := by field_simp; ring
  have hsumM := hD.add (hprod.1.mul_left A)
  have hsum : Summable (fun h : ℤ => ‖fourierCoeff f h‖*squareFourierWeight h) :=
    hsumM.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (by unfold squareFourierWeight; positivity)) hmaj
  refine ⟨hsum,?_⟩
  have hbound := hsum.tsum_le_tsum hmaj hsumM
  rw [hD.tsum_add (hprod.1.mul_left A),tsum_mul_left] at hbound
  have hDsum : (∑' m, D m) = 16*‖fourierCoeff f 0‖ := by
    exact tsum_eq_single 0 (fun m hm => if_neg hm)
      |>.trans (if_pos rfl)
  rw [hDsum] at hbound
  have hbb : (∑' m : ℤ, b m^2) = ∫ x in (0:ℝ)..1, ‖squareLiftR f2 x‖^2 := (squareCoeff_parseval f2).tsum_eq
  have hcc : (∑' m : ℤ, c m^2) = Real.pi^2/3 := by simpa only [c,div_pow,one_pow] using signed_inv_sq_sum.tsum_eq
  have hp := hprod.2
  rw [hbb,hcc] at hp
  have hA : 0 ≤ A := by change 0 ≤ 7/Real.pi^2; positivity
  exact hbound.trans (add_le_add_right (mul_le_mul_of_nonneg_left hp hA) _)

theorem actualSquareMeasure_C2_derivatives_error (n : ℕ) (hn : 0 < n)
    (f f1 f2 : C(SquareUnitCircle,ℂ))
    (h1 : ∀ x : ℝ, HasDerivAt (squareLiftR f) (squareLiftR f1 x) x)
    (h2 : ∀ x : ℝ, HasDerivAt (squareLiftR f1) (squareLiftR f2 x) x) :
    ‖(∫ x, f (x:SquareUnitCircle) ∂actualSquareMeasure n) -
      (∫ x, f (x:SquareUnitCircle) ∂centeredSquareLimitMeasure)‖ ≤
      (16*‖fourierCoeff f 0‖ + (7/Real.pi^2)*
        Real.sqrt ((∫ x in (0:ℝ)..1, ‖squareLiftR f2 x‖^2)*(Real.pi^2/3)))/(Real.pi^2*(n:ℝ)) := by
  have hc := squareCoeff_weighted_C2 f f1 f2 h1 h2
  have hs : Summable (fourierCoeff f) := by
    apply Summable.of_norm
    exact hc.1.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m =>
      le_mul_of_one_le_right (norm_nonneg _) (by unfold squareFourierWeight; linarith [abs_nonneg (m:ℝ)]))
  have he := actualSquareMeasure_fourier_series_error n hn (fourierCoeff f) f
    (hasSum_fourier_series_of_summable hs) hc.1
  exact he.trans (div_le_div_of_nonneg_right hc.2 (by positivity))

#print axioms squareCoeff_weighted_C2
#print axioms actualSquareMeasure_C2_derivatives_error
end SineSquareTail
