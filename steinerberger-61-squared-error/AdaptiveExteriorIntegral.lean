/- SPDX-License-Identifier: MIT -/
import AdaptiveExteriorJensen
import GeneralLpPrefixIntegrable
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set Finset
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

/-- The actual exterior finite-prefix integral, reduced to scalar
period-averaged tail bounds. Once H is the periodic adaptive gap tail, the
only analytic input is its p-power integral over one unit period. -/
theorem adaptiveExterior_integrated_Jensen (n M : ℕ) (hn : 2≤n) (hM : 0<M)
    (p G A : ℝ) (hp : 1<p) (hG : 0≤G) (hA : 0≤A)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hb : ∀ x, |ψ x|≤G)
    (U : Set ℝ) (hU : MeasurableSet U)
    (hsub : U⊆Ioc (prefixCycleShift M) (prefixCycleShift M+1))
    (hgap : ∀ x∈U,∀ m<M,1/(8*(M:ℝ))≤circleGap (((m:ℝ)+1)*x))
    (H : ℝ→ℝ) (hH0 : ∀ x,0≤H x)
    (hH : ∀ y,1/(8*(M:ℝ))≤circleGap y → (circleGap y)^(-p)≤H y)
    (hInt : ∀ m<M,IntegrableOn (fun x => H (((m:ℝ)+1)*x))
      (Ioc (prefixCycleShift M) (prefixCycleShift M+1)) volume)
    (hMean : ∀ m<M, (∫ x in Ioc (prefixCycleShift M) (prefixCycleShift M+1),
      H (((m:ℝ)+1)*x))≤A*(M:ℝ)^(p-1)) :
    |(n:ℝ)*(∫ x in U, ψ x*|centeredErrorPrefix n M x|^p)|≤
      G*(2/Real.pi)^p*A*((n:ℝ)^(1-p)*(M:ℝ)^(p-1)) := by
  let a := prefixCycleShift M
  let C := G*(2/Real.pi)^(p-1)*(4/Real.pi)*(n:ℝ)^(-p)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  have hC : 0≤C := by unfold C; positivity
  have hIntActual := (centeredErrorPrefix_power_mul_integrableOn_Ioc n M hn p hp
    a (a+1) (by linarith) ψ hψ G hG hb).mono_set hsub
  have hIntEach (m : ℕ) (hm : m∈range M) :
    IntegrableOn (fun x => sineWeight m*H (((m:ℝ)+1)*x)) U volume :=
      ((hInt m (Finset.mem_range.mp hm)).mono_set hsub).const_mul _
  have hIntSum : IntegrableOn (fun x => C*∑ m∈range M,sineWeight m*H (((m:ℝ)+1)*x)) U volume :=
    (integrable_finsetSum _ hIntEach).const_mul C
  have hpoint (x : ℝ) (hx : x∈U) :
      ‖ψ x*|centeredErrorPrefix n M x|^p‖≤
        C*∑ m∈range M,sineWeight m*H (((m:ℝ)+1)*x) := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have h := adaptiveExterior_pointwise_Jensen n M (by omega) hM x p hp (hgap x hx) H hH
    exact (mul_le_mul (hb x) h (Real.rpow_nonneg (abs_nonneg _) _) hG).trans_eq (by unfold C;ring)
  have hIntegralBound :
      |∫ x in U, ψ x*|centeredErrorPrefix n M x|^p|≤
        C*∑ m∈range M,sineWeight m*(A*(M:ℝ)^(p-1)) := by
    calc
      _ ≤ ∫ x in U, ‖ψ x*|centeredErrorPrefix n M x|^p‖ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=volume.restrict U)
          (fun x => ψ x*|centeredErrorPrefix n M x|^p)
      _ ≤ ∫ x in U,C*∑ m∈range M,sineWeight m*H (((m:ℝ)+1)*x) :=
        setIntegral_mono_on hIntActual.norm hIntSum hU hpoint
      _ = C*∑ m∈range M,sineWeight m*(∫ x in U,H (((m:ℝ)+1)*x)) := by
        rw [integral_const_mul,integral_finsetSum _ hIntEach]
        congr 1
        apply Finset.sum_congr rfl
        intro m _
        rw [integral_const_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply Finset.sum_le_sum
        intro m hm
        apply mul_le_mul_of_nonneg_left _ (sineWeight_nonneg _)
        refine (setIntegral_mono_set (hInt m (Finset.mem_range.mp hm))
          (Eventually.of_forall fun x => hH0 _) (Eventually.of_forall hsub)).trans
          (hMean m (Finset.mem_range.mp hm))
  have hweight := summable_sineWeight.sum_le_tsum (range M) (fun m _ => sineWeight_nonneg m)
  rw [tsum_sineWeight_eq_half] at hweight
  have hweight' : (∑ m∈range M,sineWeight m*(A*(M:ℝ)^(p-1)))≤
      (1/2)*(A*(M:ℝ)^(p-1)) := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hweight (mul_nonneg hA (Real.rpow_nonneg hM0.le _))
  rw [abs_mul,abs_of_pos hn0]
  calc
    _ ≤ (n:ℝ)*(C*((1/2)*(A*(M:ℝ)^(p-1)))) :=
      mul_le_mul_of_nonneg_left (hIntegralBound.trans (mul_le_mul_of_nonneg_left hweight' hC)) hn0.le
    _ = _ := by
      unfold C
      have he1 : (2/Real.pi)^(p-1)*(4/Real.pi)*(1/2)=(2/Real.pi)^p := by
        calc
          _ = (2/Real.pi)^(p-1)*(2/Real.pi) := by ring
          _ = (2/Real.pi)^(p-1)*(2/Real.pi)^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
      have he2 : (n:ℝ)*(n:ℝ)^(-p)=(n:ℝ)^(1-p) := by
        calc
          _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-p) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hn0]; congr 1
      calc
        _ = G*((2/Real.pi)^(p-1)*(4/Real.pi)*(1/2))*A*((n:ℝ)*(n:ℝ)^(-p)*(M:ℝ)^(p-1)) := by ring
        _ = _ := by rw [he1,he2]

#print axioms adaptiveExterior_integrated_Jensen
end SineSquareTail
