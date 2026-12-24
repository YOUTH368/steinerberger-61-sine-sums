/- SPDX-License-Identifier: MIT -/
import OneModeActualNormalizedSumBL
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology Interval BigOperators
namespace SingleModeSuperquadratic
open SineSquareTail Stein61Rate Stein61 Stein61Fourier

def modeAverage (m : ℕ) (ψ : ℝ→ℝ) (x : ℝ) : ℝ :=
  (∑ j∈Finset.range m, ψ ((x+(j:ℝ))/(m:ℝ)))/(m:ℝ)
def freqTest (n m : ℕ) (p : ℝ) (ψ : ℝ→ℝ) : ℝ :=
  (n:ℝ)*(∫ x in (0:ℝ)..1, ψ x* |cosTailError n ((m:ℝ)*x)|^p)-
    oneModeProfileMass p*modeAverage m ψ 0
def freqNormalTest (n m : ℕ) (p : ℝ) (ψ : ℝ→ℝ) : ℝ :=
  (n:ℝ)*(∫ x in (0:ℝ)..1, ψ x* |cosTailError n ((m:ℝ)*x)|^p)/halfMass n p-
    modeAverage m ψ 0

theorem modeAverage_continuous (m : ℕ) (ψ : ℝ→ℝ) (hc : Continuous ψ) :
    Continuous (modeAverage m ψ) := by
  unfold modeAverage
  exact (continuous_finsetSum _ fun j _=>hc.comp (by fun_prop)).div_const _

theorem modeAverage_bound (m : ℕ) (hm : 0<m) (ψ : ℝ→ℝ) (G : ℝ) (hb : ∀ x, |ψ x|≤G) :
    ∀ x, |modeAverage m ψ x|≤G := by
  intro x
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  unfold modeAverage
  rw [abs_div,abs_of_pos hmR,div_le_iff₀ hmR]
  calc
    _ ≤ ∑ j∈Finset.range m, |ψ ((x+(j:ℝ))/(m:ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j∈Finset.range m, G := Finset.sum_le_sum fun j _=>hb _
    _ = G*(m:ℝ) := by simp [mul_comm]

theorem modeAverage_lip (m : ℕ) (hm : 0<m) (ψ : ℝ→ℝ) (L : ℝ)
    (hL : ∀ x y, |ψ x-ψ y|≤L*|x-y|) :
    ∀ x y, |modeAverage m ψ x-modeAverage m ψ y|≤(L/(m:ℝ))*|x-y| := by
  intro x y
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  unfold modeAverage
  rw [←sub_div,abs_div,abs_of_pos hmR,div_le_iff₀ hmR,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j∈Finset.range m, |ψ ((x+(j:ℝ))/(m:ℝ))-ψ ((y+(j:ℝ))/(m:ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j∈Finset.range m, L*|x-y|/(m:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      have h := hL ((x+(j:ℝ))/(m:ℝ)) ((y+(j:ℝ))/(m:ℝ))
      rw [←sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_pos hmR] at h
      simpa only [mul_div_assoc] using h
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; field_simp

theorem modeAverage_comp (m : ℕ) (hm : 0<m) (φ : ℝ→ℝ) (hp : Function.Periodic φ 1) :
    modeAverage m (fun x=>φ ((m:ℝ)*x))=φ := by
  funext x
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  unfold modeAverage
  have h (j : ℕ) : φ ((m:ℝ)*((x+(j:ℝ))/(m:ℝ)))=φ x := by
    rw [show (m:ℝ)*((x+(j:ℝ))/(m:ℝ))=x+(j:ℝ) by field_simp]
    simpa using (hp.nat_mul j) x
  simp_rw [h]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp

theorem modeAverage_integral_eq (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 2<p)
    (ψ : ℝ→ℝ) (hc : Continuous ψ) (hper : Function.Periodic ψ 1) :
    (∫ x in (0:ℝ)..1, ψ x* |cosTailError n ((m:ℝ)*x)|^p) =
    ∫ y in (-(1/2):ℝ)..(1/2),modeAverage m ψ y* |cosTailError n y|^p := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  let f : ℝ→ℝ := fun y=>|cosTailError n y|^p
  let g : ℝ→ℝ := fun x=>ψ x*f ((m:ℝ)*x)
  let a (j : ℕ) : ℝ := ((j:ℝ)-1/2)/(m:ℝ)
  have hF : Function.Periodic f 1 := cosErrorPower_periodic n p
  have hg : Function.Periodic g 1 := by
    intro x
    unfold g
    rw [show (m:ℝ)*(x+1)=(m:ℝ)*x+(m:ℝ) by ring,hper x]
    have h := (hF.nat_mul m) ((m:ℝ)*x)
    simpa using congrArg (fun z=>ψ x*z) h
  have hI (u v : ℝ) : IntervalIntegrable g volume u v := by
    have h := ((cosErrorPower_periodic n p).intervalIntegrable₀ one_ne_zero
      (cosErrorPower_integral_unit n hn p (by linarith)).1 ((m:ℝ)*u) ((m:ℝ)*v)).comp_mul_left (c:=(m:ℝ))
    have h' : IntervalIntegrable (fun x=>f ((m:ℝ)*x)) volume u v := by
      rw [mul_div_cancel_left₀ u hmR.ne',mul_div_cancel_left₀ v hmR.ne'] at h
      exact h
    exact h'.continuousOn_mul hc.continuousOn
  have hA : (∫ x in a 0..a m,g x) = ∫ x in (0:ℝ)..1,g x := by
    have hEnd : a m=a 0+1 := by unfold a; push_cast; field_simp; ring
    rw [hEnd,hg.intervalIntegral_add_eq _ 0,zero_add]
  have hCell (j : ℕ) :
      (∫ x in a j..a (j+1),g x) =
        (m:ℝ)⁻¹*(∫ y in (-(1/2):ℝ)..(1/2),ψ ((y+(j:ℝ))/(m:ℝ))*f y) := by
    have h := intervalIntegral.integral_comp_add_mul g (inv_ne_zero hmR.ne') ((j:ℝ)/(m:ℝ))
      (a:=(-(1/2):ℝ)) (b:=(1/2:ℝ))
    simp only [inv_inv,smul_eq_mul] at h
    have h1 : (j:ℝ)/(m:ℝ)+(m:ℝ)⁻¹*(-(1/2)) = a j := by unfold a; field_simp; ring
    have h2 : (j:ℝ)/(m:ℝ)+(m:ℝ)⁻¹*(1/2) = a (j+1) := by unfold a; push_cast; field_simp; ring
    rw [h1,h2] at h
    have he (y : ℝ) : g ((j:ℝ)/(m:ℝ)+(m:ℝ)⁻¹*y)=ψ ((y+(j:ℝ))/(m:ℝ))*f y := by
      unfold g
      rw [show (j:ℝ)/(m:ℝ)+(m:ℝ)⁻¹*y=(y+(j:ℝ))/(m:ℝ) by field_simp; ring,
        show (m:ℝ)*((y+(j:ℝ))/(m:ℝ))=y+(j:ℝ) by field_simp]
      have hh := (hF.nat_mul j) y
      simpa using congrArg (fun z=>ψ ((y+(j:ℝ))/(m:ℝ))*z) hh
    simp_rw [he] at h
    rw [h]
    field_simp
  change (∫ x in (0:ℝ)..1,g x)=_
  rw [←hA,←intervalIntegral.sum_integral_adjacent_intervals (fun k _=>hI (a k) (a (k+1)))]
  simp_rw [hCell,←Finset.mul_sum]
  have hI' : ∀ j∈Finset.range m, IntervalIntegrable (fun y=>ψ ((y+(j:ℝ))/(m:ℝ))*f y) volume (-(1/2)) (1/2) := by
    intro j _
    exact ((cosErrorPower_periodic n p).intervalIntegrable₀ one_ne_zero (cosErrorPower_integral_unit n hn p (by linarith)).1 _ _).continuousOn_mul (hc.comp (by fun_prop)).continuousOn
  rw [←intervalIntegral.integral_finsetSum hI',←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  unfold modeAverage
  dsimp only
  rw [←Finset.sum_mul]
  field_simp
  ring

theorem freqTest_eq_average (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 2<p)
    (ψ : ℝ→ℝ) (hc : Continuous ψ) (hper : Function.Periodic ψ 1) :
    freqTest n m p ψ=oneModeTest n p (modeAverage m ψ) := by
  unfold freqTest oneModeTest
  rw [modeAverage_integral_eq n m hn hm p hp ψ hc hper]

theorem freqNormalTest_eq_average (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 2<p)
    (ψ : ℝ→ℝ) (hc : Continuous ψ) (hper : Function.Periodic ψ 1) :
    freqNormalTest n m p ψ=normalOneModeTest n p (modeAverage m ψ) := by
  unfold freqNormalTest normalOneModeTest
  rw [modeAverage_integral_eq n m hn hm p hp ψ hc hper]

#print axioms freqTest_eq_average
#print axioms freqNormalTest_eq_average
end SingleModeSuperquadratic
