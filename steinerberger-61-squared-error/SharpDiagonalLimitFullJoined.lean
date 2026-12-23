/- SPDX-License-Identifier: MIT -/
import SharpDiagonalActualModelIntegralJoined
import SharpOscillatoryLogDirect
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
open scoped Topology
namespace SineSharpLower
open Stein61 Stein61Rate

theorem diagonal_model_integral_approx (n : ℕ) (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    |(∫ x in a..b, diagonalModel n x)-abelW n^2/(8*Real.pi^2)*Real.log (b/a)| ≤
      abelW n^2/(8*Real.pi^2*(2*(n:ℝ)+1)*Real.pi*a) := by
  let Ω := (2*(n:ℝ)+1)*Real.pi
  have hΩ : 0<Ω := by dsimp [Ω]; positivity
  have h := sineSq_log_integral a b Ω ha hab hΩ.ne'
  rw [abs_of_pos hΩ] at h
  have he (x : ℝ) : diagonalModel n x =
      (abelW n^2/(4*Real.pi^2))*((Real.sin (Ω*x))^2/x) := by
    unfold diagonalModel abelU Ω
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
      show abelW n^2/(8*Real.pi^2)*Real.log (b/a)=
        abelW n^2/(4*Real.pi^2)*((1/2)*Real.log (b/a)) by ring,← mul_sub,abs_mul,
      abs_of_nonneg (by positivity : 0≤abelW n^2/(4*Real.pi^2))]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  dsimp [Ω]
  have hN : 0<(2*(n:ℝ)+1) := by positivity
  field_simp [ha.ne',Real.pi_ne_zero,hN.ne']
  all_goals ring

/-- On the large window, the exact leading logarithmic coefficient is isolated
with a quantitative remainder; valid for every positive cut interval. -/
theorem diagonal_large_window (n : ℕ) (a b : ℝ) (ha : 0<a) (hab : a≤b) (hb : b≤1/2) :
    |(∫ x in a..b, x*cosTailError n x^2)-abelW n^2/(8*Real.pi^2)*Real.log (b/a)| ≤
      abelW n^2*abelW (n+1)*(1/a-1/b)+abelW n^2*(b-a)+
      abelW n^2/(8*Real.pi^2*(2*(n:ℝ)+1)*Real.pi*a) := by
  exact (abs_sub_le (∫ x in a..b, x*cosTailError n x^2)
    (∫ x in a..b,diagonalModel n x) _).trans
    (add_le_add (diagonal_integral_model_error n a b ha hab hb) (diagonal_model_integral_approx n a b ha hab))


#print axioms diagonal_model_integral_approx
#print axioms diagonal_large_window
end SineSharpLower

/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
open scoped Topology
namespace SineSharpLower
open Stein61 Stein61Rate

def diagonalNearConst : ℝ := 4*(logSinRateConst+4)^2+2

theorem diagonalNearConst_nonneg : 0≤diagonalNearConst := by
  unfold diagonalNearConst
  positivity

theorem cosErrorPower_two_eq_sq (n : ℕ) (x : ℝ) :
    cosErrorPower n 2 x=(cosTailError n x)^2 := by
  unfold cosErrorPower cosTailError
  rw [Real.rpow_two,sq_abs]

theorem scalarSquare_integrable_unit (n : ℕ) (hn : 2≤n) :
    IntervalIntegrable (fun x=>cosTailError n x^2) volume 0 1 := by
  have h := (cosErrorPower_integral_unit n hn 2 (by norm_num)).1
  rw [show cosErrorPower n 2=(fun x=>cosTailError n x^2) from funext (cosErrorPower_two_eq_sq n)] at h
  exact h

theorem scalarSquare_integral_unit_le (n : ℕ) (hn : 2≤n) :
    (∫ x in (0:ℝ)..1,cosTailError n x^2)≤diagonalNearConst/(n:ℝ) := by
  have h := cosErrorPower_p_moment_unit_upper n hn 2 (by norm_num)
  rw [show cosErrorPower n 2=(fun x=>cosTailError n x^2) from funext (cosErrorPower_two_eq_sq n)] at h
  simp only [Real.rpow_two] at h
  refine h.trans_eq ?_
  unfold diagonalNearConst
  ring

theorem near_diagonal_weighted_bound (n : ℕ) (hn : 2≤n) :
    0≤(∫ x in (0:ℝ)..(1/(n:ℝ)),x*cosTailError n x^2) ∧
    (∫ x in (0:ℝ)..(1/(n:ℝ)),x*cosTailError n x^2)≤diagonalNearConst/(n:ℝ)^2 := by
  let q := 1/(n:ℝ)
  have hq : 0≤q := by positivity
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  have hq1 : q≤1 := by dsimp [q]; apply (div_le_iff₀ (by positivity : (0:ℝ)<n)).2; linarith
  have hu := scalarSquare_integrable_unit n hn
  have hi : IntervalIntegrable (fun x=>cosTailError n x^2) volume 0 q := by
    apply hu.mono_set
    rw [uIcc_of_le hq,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hq1
  have hJ := hi.continuousOn_mul continuousOn_id
  have hnonneg : 0≤(∫ x in (0:ℝ)..q,x*cosTailError n x^2) :=
    intervalIntegral.integral_nonneg hq (fun x hx=>mul_nonneg hx.1 (sq_nonneg _))
  have hK : (∫ x in (0:ℝ)..q,x*cosTailError n x^2)≤
        q*(∫ x in (0:ℝ)..q,cosTailError n x^2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hq hJ (hi.const_mul q)
      (fun x hx=>mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _))
  have hM := intervalIntegral.integral_mono_interval (c:=0) (d:=1) le_rfl hq hq1
      (Eventually.of_forall fun _=>sq_nonneg _) hu
  refine ⟨hnonneg,hK.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (hM.trans (scalarSquare_integral_unit_le n hn)) hq).trans_eq ?_
  dsimp [q]
  ring

theorem scalarDiagonal_integrable_cutoff (n : ℕ) (hn : 2≤n) (b : ℝ) (hb0 : 0≤b) (hb1 : b≤1) :
    IntervalIntegrable (fun x=>x*cosTailError n x^2) volume 0 b := by
  have hI := scalarSquare_integrable_unit n hn
  have hi : IntervalIntegrable (fun x=>cosTailError n x^2) volume 0 b := by
    apply hI.mono_set
    rw [uIcc_of_le hb0,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hb1
  exact hi.continuousOn_mul continuousOn_id

/-- Fixed positive upper cutoff, with explicit O(n^-2) unnormalized error. -/
theorem diagonal_fixed_cutoff_error (n : ℕ) (hn : 2≤n) (b : ℝ) (hb : b≤1/2)
    (hcut : 1/(n:ℝ)≤b) :
    |(∫ x in (0:ℝ)..b,x*cosTailError n x^2)-
       abelW n^2/(8*Real.pi^2)*Real.log ((n:ℝ)*b)| ≤
       diagonalNearConst/(n:ℝ)^2+abelW n^2*2 := by
  let q := 1/(n:ℝ)
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  have hq : 0<q := by positivity
  have hb0 : 0<b := hq.trans_le hcut
  have hi := scalarDiagonal_integrable_cutoff n hn q hq.le (by linarith)
  have hj := scalarDiagonal_integrable_positive n q b hq hcut hb
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi hj
  have hnear := near_diagonal_weighted_bound n hn
  have hlarge := diagonal_large_window n q b hq hcut hb
  have hA : abelW n^2*abelW (n+1)*(1/q-1/b)≤abelW n^2 := by
    have hqinv : 1/q=(n:ℝ) := by dsimp [q]; simp [one_div]
    rw [hqinv]
    have h : abelW (n+1)*((n:ℝ)-1/b)≤1 := by
      unfold abelW
      push_cast
      rw [one_div_mul_eq_div]
      apply (div_le_iff₀ (by positivity)).2
      linarith [show 0≤1/b by positivity]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (abelW n))]
  have hB : abelW n^2*(b-q)≤abelW n^2/2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show b-q≤1/2 by linarith) (sq_nonneg (abelW n))]
  have hC : abelW n^2/(8*Real.pi^2*(2*(n:ℝ)+1)*Real.pi*q)≤abelW n^2/2 := by
    have hp : (1:ℝ)≤Real.pi := by
      have hs := Real.sin_le (show 0≤Real.pi/2 by positivity)
      rw [Real.sin_pi_div_two] at hs
      linarith
    have he : (2*(n:ℝ)+1)*q=2+q := by dsimp [q]; field_simp
    rw [show 8*Real.pi^2*(2*(n:ℝ)+1)*Real.pi*q=8*Real.pi^3*((2*(n:ℝ)+1)*q) by ring,he]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
    have hpi : (1:ℝ)≤Real.pi^3 := by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hp 3
    nlinarith [mul_le_mul_of_nonneg_left (show (2:ℝ)≤2+q by linarith) (show 0≤Real.pi^3 by positivity)]
  rw [← hsplit]
  have he : b/q=(n:ℝ)*b := by dsimp [q]; simp [div_eq_mul_inv,mul_comm]
  rw [← he]
  rw [show (∫ x in (0:ℝ)..q,x*cosTailError n x^2)+(∫ x in q..b,x*cosTailError n x^2)-
      abelW n^2/(8*Real.pi^2)*Real.log (b/q) =
      (∫ x in (0:ℝ)..q,x*cosTailError n x^2)+((∫ x in q..b,x*cosTailError n x^2)-
      abelW n^2/(8*Real.pi^2)*Real.log (b/q)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hnear.1]
  have hsum := add_le_add hnear.2 hlarge
  linarith

theorem abelW_scaled_tendsto_one :
    Tendsto (fun n : ℕ=> (n:ℝ)*abelW n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ=>1-abelW n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=1)).sub abelW_tendsto
  convert h using 1
  funext n
  unfold abelW
  have hn : (0:ℝ)≤n := Nat.cast_nonneg _
  field_simp
  ring

/-- Exact scalar diagonal logarithmic coefficient for a fixed positive
upper cutoff b≤1/2. This is the one-sided half of the full-circle
coefficient 1/(4π²). -/
theorem diagonal_fixed_cutoff_limit (b : ℝ) (hb0 : 0<b) (hb : b≤1/2) :
    Tendsto (fun n : ℕ => (n:ℝ)^2/Real.log (n:ℝ)*
      (∫ x in (0:ℝ)..b, x*cosTailError n x^2)) atTop
      (𝓝 (1/(8*Real.pi^2))) := by
  let I := fun n : ℕ=>∫ x in (0:ℝ)..b,x*cosTailError n x^2
  let M := fun n : ℕ=>abelW n^2/(8*Real.pi^2)*Real.log ((n:ℝ)*b)
  let S := fun n : ℕ=>(n:ℝ)^2/Real.log (n:ℝ)
  have hlog : Tendsto (fun n : ℕ=>Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogInv : Tendsto (fun n : ℕ=>(Real.log (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hscale := abelW_scaled_tendsto_one.pow 2
  have hratio : Tendsto (fun n : ℕ=>Real.log ((n:ℝ)*b)/Real.log (n:ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x:=1)).add (hlogInv.const_mul (Real.log b))
    apply (show Tendsto (fun n : ℕ=>1+Real.log b*(Real.log (n:ℝ))⁻¹) atTop (𝓝 1) by simpa using h).congr' _
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hnR : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have hl : 0<Real.log (n:ℝ) := Real.log_pos hnR
    rw [Real.log_mul (by positivity) hb0.ne']
    field_simp [hl.ne']
  have hmain : Tendsto (fun n=>S n*M n) atTop (𝓝 (1/(8*Real.pi^2))) := by
    have h := (hscale.div_const (8*Real.pi^2)).mul hratio
    convert h using 1
    · funext n
      dsimp [S,M]
      ring
    · norm_num
  have hbound : ∀ᶠ n in atTop, ‖S n*(I n-M n)‖≤
      (diagonalNearConst+2*((n:ℝ)*abelW n)^2)/Real.log (n:ℝ) := by
    have hcut₀ : Tendsto (fun n : ℕ=>1/(n:ℝ)) atTop (𝓝 0) := by
      simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    have hcut : ∀ᶠ n : ℕ in atTop, 1/(n:ℝ)≤b := hcut₀.eventually_le_const hb0
    filter_upwards [eventually_ge_atTop (2:ℕ),hcut] with n hn hc
    have hnR : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have hl : 0<Real.log (n:ℝ) := Real.log_pos hnR
    have h := diagonal_fixed_cutoff_error n hn b hb hc
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by dsimp [S]; positivity : 0≤S n)]
    refine (mul_le_mul_of_nonneg_left h (by dsimp [S]; positivity)).trans_eq ?_
    dsimp [S]
    field_simp [show (n:ℝ)≠0 by positivity]
  have hzero := ((tendsto_const_nhds (x:=diagonalNearConst)).add (hscale.const_mul 2)).div_atTop hlog
  have hdiff : Tendsto (fun n : ℕ=>S n*(I n-M n)) atTop (𝓝 0) :=
    squeeze_zero_norm' hbound hzero
  have h := hdiff.add hmain
  convert h using 1
  · funext n
    dsimp [I,S,M]
    ring
  · simp

#print axioms near_diagonal_weighted_bound
#print axioms diagonal_fixed_cutoff_error
#print axioms diagonal_fixed_cutoff_limit
end SineSharpLower

/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
open scoped Topology
namespace SineSharpLower
open Stein61 Stein61Rate

theorem circleGap_eq_min_unit (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    circleGap x=min x (1-x) := by
  by_cases h : x=1
  · subst x
    norm_num [circleGap]
  · have hx1 : x<1 := lt_of_le_of_ne hx.2 h
    unfold circleGap
    rw [Int.fract_eq_self.mpr ⟨hx.1,hx1⟩]

theorem scalarSquare_reflect (n : ℕ) (x : ℝ) :
    cosTailError n (1-x)^2=cosTailError n x^2 := by
  simp_rw [← cosErrorPower_two_eq_sq]
  exact cosErrorPower_reflect n 2 x

/-- Actual scalar weighted diagonal integral on the whole circle is exactly
twice the positive half-cell integral. -/
theorem diagonal_circle_integral_eq (n : ℕ) (hn : 2≤n) :
    (∫ x in (0:ℝ)..1,circleGap x*cosTailError n x^2) =
      2*(∫ x in (0:ℝ)..(1/2),x*cosTailError n x^2) := by
  let F := fun x : ℝ=>min x (1-x)*cosTailError n x^2
  have hI0 := scalarSquare_integrable_unit n hn
  have hf : IntervalIntegrable F volume 0 1 := hI0.continuousOn_mul (by
    fun_prop : ContinuousOn (fun x : ℝ=>min x (1-x)) (uIcc 0 1))
  have hfL := hf.mono_set (by rw [uIcc_of_le (by norm_num : (0:ℝ)≤1/2),uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl (by norm_num))
  have hfR := hf.mono_set (by rw [uIcc_of_le (by norm_num : (1/2:ℝ)≤1),uIcc_of_le zero_le_one]; exact Icc_subset_Icc (by norm_num) le_rfl)
  have he : (∫ x in (0:ℝ)..1,circleGap x*cosTailError n x^2)=∫ x in (0:ℝ)..1,F x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    simp [F,circleGap_eq_min_unit x hx]
  have hL : (∫ x in (0:ℝ)..(1/2),F x)=∫ x in (0:ℝ)..(1/2),x*cosTailError n x^2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1/2)]
    intro x hx
    simp [F,min_eq_left (show x≤1-x by linarith [hx.2])]
  have hR : (∫ x in (1/2:ℝ)..1,F x)=∫ x in (0:ℝ)..(1/2),F x := by
    have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1/2) F 1
    have hr (x : ℝ) : F (1-x)=F x := by
      unfold F
      rw [scalarSquare_reflect,show 1-(1-x)=x by ring,min_comm]
    simp_rw [hr] at h
    norm_num at h
    exact h.symm
  rw [he,← intervalIntegral.integral_add_adjacent_intervals hfL hfR,hR,hL]
  ring

/-- Exact full-circle diagonal coefficient for the actual centered scalar
cosine tail. The normalization is n²/log n, i.e. n/log n times the
normalized first moment n∫ d(x) T_n². -/
theorem diagonal_circle_limit :
    Tendsto (fun n : ℕ=>(n:ℝ)^2/Real.log (n:ℝ)*
      (∫ x in (0:ℝ)..1,circleGap x*cosTailError n x^2)) atTop
      (𝓝 (1/(4*Real.pi^2))) := by
  have h := (diagonal_fixed_cutoff_limit (1/2) (by norm_num) le_rfl).const_mul 2
  have ht : Tendsto (fun n : ℕ=>2*((n:ℝ)^2/Real.log (n:ℝ)*(∫ x in (0:ℝ)..(1/2),x*cosTailError n x^2))) atTop
      (𝓝 (1/(4*Real.pi^2))) := by
    convert h using 1
    · ring
  apply ht.congr' _
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  rw [diagonal_circle_integral_eq n hn]
  ring

#print axioms diagonal_circle_integral_eq
#print axioms diagonal_circle_limit
end SineSharpLower

/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
noncomputable section
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Global

theorem scalarLead_periodic (n : ℕ) : Function.Periodic (scalarLead n) 1 := by
  intro x
  unfold scalarLead abelU
  rw [show (2*(n:ℝ)+1)*Real.pi*(x+1)=(2*(n:ℝ)+1)*Real.pi*x+(n:ℝ)*(2*Real.pi)+Real.pi by ring,
    Real.sin_add_pi,Real.sin_add_nat_mul_two_pi,
    show Real.pi*(x+1)=Real.pi*x+Real.pi by ring,Real.sin_add_pi]
  ring

theorem scalarLead_even (n : ℕ) (x : ℝ) : scalarLead n (-x)=scalarLead n x := by
  unfold scalarLead abelU
  simp only [mul_neg,Real.sin_neg]
  ring

theorem scalarLead_eq_gap (n : ℕ) (x : ℝ) : scalarLead n x=scalarLead n (circleGap x) := by
  have hp := scalarLead_periodic n
  have he : scalarLead n (Int.fract x)=scalarLead n x := by
    unfold Int.fract
    simpa [sub_eq_add_neg] using hp.int_mul (-⌊x⌋) x
  rw [← he]
  unfold circleGap
  by_cases h : Int.fract x≤1-Int.fract x
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_not_ge h)]
    rw [show 1-Int.fract x= -Int.fract x+1 by ring,hp _,scalarLead_even]

theorem scalarTail_eq_gap (n : ℕ) (x : ℝ) (hx : 0<circleGap x) :
    cosTailError n x=cosTailError n (circleGap x) := by
  unfold cosTailError
  rw [cosHarmonic_circleGap n x,Stein61Global.abs_sin_eq_sin_circleGap]
  have h := halfcell_sin_bounds (circleGap x) hx (circleGap_bounds _).2
  have hs : 0<Real.sin (Real.pi*circleGap x) := by linarith
  rw [abs_of_pos hs]

theorem scalarLead_error_global (n : ℕ) (x : ℝ) (hx : 0<circleGap x) :
    |cosTailError n x-scalarLead n x|≤abelW n*abelW (n+1)/(8*(circleGap x)^2) := by
  rw [scalarTail_eq_gap n x hx,scalarLead_eq_gap n x]
  exact scalarLead_error n (circleGap x) hx (circleGap_bounds x).2

/-- Global leading sine quotient with exact pointwise remainder at all
nonresonant points. Strengthened sine denominator, no fixed mode cutoff. -/
theorem scalarLead_error_sin_global (n : ℕ) (x : ℝ) (hx : 0<circleGap x) :
    |cosTailError n x-scalarLead n x|≤abelW n*abelW (n+1)/(2*Real.sin (Real.pi*x)^2) := by
  let y := circleGap x
  have hy : 0<y := hx
  have hy2 : y≤1/2 := (circleGap_bounds x).2
  have hs : 0<Real.sin (Real.pi*y) := by
    have h := (halfcell_sin_bounds y hy hy2).1
    linarith
  have h := scalar_abel_actual n y hy hy2
  have he : 2*Real.sin (Real.pi*y)*(cosTailError n y-scalarLead n y)=
      2*Real.sin (Real.pi*y)*cosTailError n y-abelW n*abelU n y := by
    unfold scalarLead
    field_simp
  rw [← he,abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.sin (Real.pi*y))] at h
  have h' : |cosTailError n y-scalarLead n y|≤(abelW n*abelW (n+1)/Real.sin (Real.pi*y))/(2*Real.sin (Real.pi*y)) :=
    (le_div_iff₀ (by positivity : 0<2*Real.sin (Real.pi*y))).2 (by rw [mul_comm]; exact h)
  rw [scalarTail_eq_gap n x hx,scalarLead_eq_gap n x]
  rw [← sq_abs (Real.sin (Real.pi*x)),Stein61Global.abs_sin_eq_sin_circleGap]
  change |cosTailError n y-scalarLead n y|≤_
  refine h'.trans_eq ?_
  rw [div_div]
  ring

#print axioms scalarLead_periodic
#print axioms scalarLead_error_global
#print axioms scalarLead_error_sin_global
end SineSharpLower
