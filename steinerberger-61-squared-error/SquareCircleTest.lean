/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SineSquareTail

abbrev SquareUnitCircle := AddCircle (1:ℝ)
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

theorem circleTest_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (ψ : C(SquareUnitCircle,ℂ)) :
    Integrable (fun x : ℝ => ψ (x:SquareUnitCircle)) μ := by
  have hc : Continuous (fun x : ℝ => ψ (x:SquareUnitCircle)) :=
    ψ.continuous.comp (AddCircle.continuous_mk' 1)
  exact Integrable.of_bound hc.aestronglyMeasurable ‖ψ‖
    (Eventually.of_forall (fun x => ψ.norm_coe_le_norm _))

def circleTestLinear (μ : Measure ℝ) [IsFiniteMeasure μ] : C(SquareUnitCircle,ℂ) →ₗ[ℂ] ℂ where
  toFun ψ := ∫ x, ψ (x:SquareUnitCircle) ∂μ
  map_add' ψ χ := by
    change (∫ x, ψ (x:SquareUnitCircle)+χ (x:SquareUnitCircle) ∂μ) = _
    exact integral_add (circleTest_integrable μ ψ) (circleTest_integrable μ χ)
  map_smul' c ψ := by
    change (∫ x, c • ψ (x:SquareUnitCircle) ∂μ) = _
    exact integral_smul c _

theorem norm_circleTestLinear_le (μ : Measure ℝ) [IsFiniteMeasure μ] (ψ : C(SquareUnitCircle,ℂ)) :
    ‖circleTestLinear μ ψ‖ ≤ μ.real Set.univ*‖ψ‖ := by
  change ‖∫ x, ψ (x:SquareUnitCircle) ∂μ‖ ≤ _
  have h := norm_integral_le_of_norm_le_const (μ:=μ) (C:=‖ψ‖)
    (Eventually.of_forall (fun x : ℝ => ψ.norm_coe_le_norm (x:SquareUnitCircle)))
  exact h.trans_eq (mul_comm _ _)

def circleTestCLM (μ : Measure ℝ) [IsFiniteMeasure μ] : C(SquareUnitCircle,ℂ) →L[ℂ] ℂ :=
  (circleTestLinear μ).mkContinuous (μ.real Set.univ) (norm_circleTestLinear_le μ)

theorem norm_circleTestCLM_le (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ‖circleTestCLM μ‖ ≤ μ.real Set.univ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem circleTestCLM_apply (μ : Measure ℝ) [IsFiniteMeasure μ] (ψ : C(SquareUnitCircle,ℂ)) :
    circleTestCLM μ ψ = ∫ x, ψ (x:SquareUnitCircle) ∂μ := rfl

theorem circleTestCLM_fourier_re (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℤ) :
    (circleTestCLM μ (fourier h)).re = ∫ x, Real.cos (2*Real.pi*(h:ℝ)*x) ∂μ := by
  rw [circleTestCLM_apply]
  have hre := integral_re (circleTest_integrable μ (fourier h))
  change (∫ x, (fourier h (x:SquareUnitCircle)).re ∂μ) = (∫ x, fourier h (x:SquareUnitCircle) ∂μ).re at hre
  rw [← hre]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [fourier_coe_apply]
  simp only [Complex.ofReal_one]
  have he : (2*(Real.pi:ℂ)*Complex.I*(h:ℂ)*(x:ℂ)/(1:ℂ)) =
      ((2*Real.pi*(h:ℝ)*x:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [he,Complex.exp_ofReal_mul_I_re]

theorem circleTestCLM_fourier_im (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℤ) :
    (circleTestCLM μ (fourier h)).im = ∫ x, Real.sin (2*Real.pi*(h:ℝ)*x) ∂μ := by
  rw [circleTestCLM_apply]
  have him := integral_im (circleTest_integrable μ (fourier h))
  change (∫ x, (fourier h (x:SquareUnitCircle)).im ∂μ) = (∫ x, fourier h (x:SquareUnitCircle) ∂μ).im at him
  rw [← him]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [fourier_coe_apply]
  simp only [Complex.ofReal_one]
  have he : (2*(Real.pi:ℂ)*Complex.I*(h:ℂ)*(x:ℂ)/(1:ℂ)) =
      ((2*Real.pi*(h:ℝ)*x:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [he,Complex.exp_ofReal_mul_I_im]

#print axioms circleTestCLM_fourier_re
#print axioms circleTestCLM_fourier_im
#print axioms norm_circleTestCLM_le
/-- Uniformly bounded continuous linear maps which converge on a family with dense span
converge pointwise on the whole normed domain. -/
theorem square_tendsto_apply_of_tendsto_dense_span
    {E F ι κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {l : Filter ι} (L : ι → E →L[ℂ] F) (L₀ : E →L[ℂ] F)
    (u : κ → E) (hDense : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤)
    (M : ℝ) (hM : ∀ᶠ i in l, ‖L i‖ ≤ M)
    (h : ∀ k, Tendsto (fun i => L i (u k)) l (𝓝 (L₀ (u k)))) (f : E) :
    Tendsto (fun i => L i f) l (𝓝 (L₀ f)) := by
  have hs (v : E) (hv : v ∈ Submodule.span ℂ (Set.range u)) :
      Tendsto (fun i => L i v) l (𝓝 (L₀ v)) := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact h j
    | zero => simpa only [map_zero] using (tendsto_const_nhds (x := (0 : F)))
    | add x y hx hy hx' hy' => simpa only [map_add] using hx'.add hy'
    | smul a x hx hx' => simpa only [map_smul] using hx'.const_smul a
  have hcl : f ∈ closure (↑(Submodule.span ℂ (Set.range u)) : Set E) := by
    change f ∈ (Submodule.span ℂ (Set.range u)).topologicalClosure
    rw [hDense]
    exact Submodule.mem_top
  let K := max M 0 + ‖L₀‖ + 1
  have hK : 0 < K := by
    dsimp [K]
    linarith [le_max_right M 0, norm_nonneg L₀]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨v, hv, hfv⟩ := Metric.mem_closure_iff.mp hcl (ε / (2*K)) (by positivity)
  have hh := Metric.tendsto_nhds.mp (hs v hv) (ε/2) (by positivity)
  filter_upwards [hh, hM] with i hi hiM
  rw [dist_eq_norm] at hfv hi ⊢
  have hop : ‖L i - L₀‖ ≤ K := by
    refine (norm_sub_le _ _).trans ?_
    dsimp [K]
    linarith [le_max_left M 0]
  have hbd : ‖(L i - L₀) (f - v)‖ < ε/2 := by
    calc
      _ ≤ ‖L i - L₀‖ * ‖f - v‖ := (L i - L₀).le_opNorm _
      _ ≤ K * ‖f - v‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)
      _ < K * (ε/(2*K)) := mul_lt_mul_of_pos_left hfv hK
      _ = ε/2 := by field_simp
  have he : L i f - L₀ f = (L i - L₀) (f - v) + (L i v - L₀ v) := by
    simp only [sub_apply, map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem square_tendsto_apply_of_tendsto_fourier
    {ι : Type*} {l : Filter ι}
    (L : ι → C(SquareUnitCircle, ℂ) →L[ℂ] ℂ)
    (L₀ : C(SquareUnitCircle, ℂ) →L[ℂ] ℂ)
    (M : ℝ) (hM : ∀ᶠ i in l, ‖L i‖ ≤ M)
    (h : ∀ k : ℤ, Tendsto (fun i => L i (fourier k)) l (𝓝 (L₀ (fourier k))))
    (f : C(SquareUnitCircle, ℂ)) :
    Tendsto (fun i => L i f) l (𝓝 (L₀ f)) :=
  square_tendsto_apply_of_tendsto_dense_span L L₀ fourier span_fourier_closure_eq_top M hM h f

#print axioms square_tendsto_apply_of_tendsto_fourier
end SineSquareTail
