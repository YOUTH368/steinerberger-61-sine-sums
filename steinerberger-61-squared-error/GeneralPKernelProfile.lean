/- SPDX-License-Identifier: MIT -/
import GeneralPDenominator
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
set_option warningAsError true
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace SineGeneralP

abbrev ProfileLp (p : ℝ) := Lp ℝ (ENNReal.ofReal p) (volume : Measure ℝ)

theorem memLp_dilation {p : ℝ} (K : ℝ → ℝ)
    (hK : MemLp K (ENNReal.ofReal p) volume) {a : ℝ} (ha : 0 < a) :
    MemLp (fun x => K (a*x)) (ENNReal.ofReal p) volume := by
  have hm : Measure.map (fun x : ℝ => a*x) volume = ENNReal.ofReal a⁻¹ • volume := by
    simpa only [smul_eq_mul,Module.finrank_self,pow_one,abs_of_nonneg (inv_nonneg.mpr ha.le)] using
      (Measure.map_addHaar_smul (μ := (volume : Measure ℝ)) ha.ne')
  have h' : MemLp K (ENNReal.ofReal p) (Measure.map (fun x : ℝ => a*x) volume) := by
    rw [hm]
    exact hK.smul_measure ENNReal.ofReal_ne_top
  exact (measurableEmbedding_mulLeft₀ ha.ne').memLp_map_measure_iff.mp h'

def dilatedLp {p : ℝ} (K : ℝ → ℝ) (hK : MemLp K (ENNReal.ofReal p) volume)
    (a : ℝ) (ha : 0 < a) : ProfileLp p := (memLp_dilation K hK ha).toLp (fun x => K (a*x))

theorem dilatedLp_ae {p : ℝ} (K : ℝ → ℝ) (hK : MemLp K (ENNReal.ofReal p) volume)
    (a : ℝ) (ha : 0 < a) :
    (dilatedLp K hK a ha : ℝ → ℝ) =ᵐ[volume] fun x => K (a*x) := by
  unfold dilatedLp
  exact (memLp_dilation K hK ha).coeFn_toLp

theorem lp_norm_powerMass {p : ℝ} (hp : 0 < p) (g : ProfileLp p) :
    ‖g‖^p = powerMass p (g : ℝ → ℝ) := by
  rw [Lp.norm_def,toReal_eLpNorm (Lp.aestronglyMeasurable g),
    lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable g),
    ENNReal.toReal_ofReal hp.le]
  unfold powerMass
  simp_rw [Real.norm_eq_abs]
  rw [← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _),
    inv_mul_cancel₀ hp.ne',Real.rpow_one]

theorem powerMass_dilation (p : ℝ) {a : ℝ} (ha : 0 < a) (K : ℝ → ℝ) :
    powerMass p (fun x => K (a*x)) = a⁻¹*powerMass p K := by
  unfold powerMass
  rw [Measure.integral_comp_mul_left (fun y => |K y|^p) a,abs_of_nonneg (inv_nonneg.mpr ha.le),smul_eq_mul]

theorem dilatedLp_norm_power {p : ℝ} (hp : 0 < p) (K : ℝ → ℝ)
    (hK : MemLp K (ENNReal.ofReal p) volume) {a : ℝ} (ha : 0 < a) :
    ‖dilatedLp K hK a ha‖^p = a⁻¹ * ‖hK.toLp K‖^p := by
  rw [lp_norm_powerMass hp,lp_norm_powerMass hp]
  unfold powerMass
  calc
    _ = ∫ x : ℝ, |K (a*x)|^p := by
      apply integral_congr_ae
      filter_upwards [dilatedLp_ae K hK a ha] with x hx
      rw [hx]
    _ = a⁻¹ * ∫ x : ℝ, |K x|^p := powerMass_dilation p ha K
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hK.coeFn_toLp] with x hx
      rw [hx]

theorem dilatedLp_norm_le {p : ℝ} (hp : 0 < p) (K : ℝ → ℝ)
    (hK : MemLp K (ENNReal.ofReal p) volume) {a : ℝ} (ha : 0 < a) (ha1 : 1 ≤ a) :
    ‖dilatedLp K hK a ha‖ ≤ ‖hK.toLp K‖ := by
  have h1 : 0 ≤ ‖dilatedLp K hK a ha‖ := ENNReal.toReal_nonneg
  have h2 : 0 ≤ ‖hK.toLp K‖ := ENNReal.toReal_nonneg
  apply (Real.rpow_le_rpow_iff h1 h2 hp).mp
  rw [dilatedLp_norm_power hp K hK ha]
  exact mul_le_of_le_one_left (Real.rpow_nonneg h2 _)
    (inv_le_one_of_one_le₀ ha1)

/-- The actual kernel-frequency family in the rescaled coordinates. -/
def kernelFamily {p : ℝ} (K : ℝ → ℝ)
    (hK : MemLp K (ENNReal.ofReal p) volume) (k : ℕ) : ProfileLp p :=
  dilatedLp K hK ((k:ℝ)+1) (by positivity)

def rawDenomCoeff (q : ℝ) (k : ℕ) : ℝ :=
  4/(Real.pi*(4*(q*((k:ℝ)+1))^2-1))

def denomProfile (q : ℝ) (K : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, rawDenomCoeff q k * K (q*((k:ℝ)+1)*x)

theorem denomProfile_scaled_pointwise {q : ℝ} (hq : 0 < q) (K : ℝ → ℝ) (x : ℝ) :
    q^2*denomProfile q K (q⁻¹*x) =
      ∑' k : ℕ, scaledCoeff q k * K (((k:ℝ)+1)*x) := by
  unfold denomProfile
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  have he : q*((k:ℝ)+1)*(q⁻¹*x)=((k:ℝ)+1)*x := by
    field_simp [hq.ne']
  rw [he, scaledCoeff, rawDenomCoeff]
  ring

def limitingKernelProfile (K : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, leadCoeff k * K (((k:ℝ)+1)*x)

/-- Pointwise almost-everywhere identification of the absolutely convergent
weighted series in real Lp with the corresponding scalar kernel series. -/
theorem weightedKernel_ae {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 0 < p)
    (K : ℝ → ℝ) (hK : MemLp K (ENNReal.ofReal p) volume)
    (w : ℕ → ℝ) (hw : Summable w) (hw0 : ∀ k, 0 ≤ w k) :
    ((∑' k, w k • kernelFamily K hK k : ProfileLp p) : ℝ → ℝ) =ᵐ[volume]
      fun x => ∑' k : ℕ, w k * K (((k:ℝ)+1)*x) := by
  have hknorm (k : ℕ) : ‖kernelFamily K hK k‖ ≤ ‖hK.toLp K‖ :=
    dilatedLp_norm_le hp K hK (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hn : Summable (fun k => ‖w k • kernelFamily K hK k‖) := by
    apply (hw.mul_right ‖hK.toLp K‖).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw0 k)]
    exact mul_le_mul_of_nonneg_left (hknorm k) (hw0 k)
  have he := Lp.coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hn)
  have hterm : ∀ᵐ x : ℝ ∂volume, ∀ k : ℕ,
      (w k • kernelFamily K hK k : ProfileLp p) x = w k*K (((k:ℝ)+1)*x) := by
    apply ae_all_iff.2
    intro k
    filter_upwards [Lp.coeFn_smul (w k) (kernelFamily K hK k),
      dilatedLp_ae K hK ((k:ℝ)+1) (by positivity)] with x h1 h2
    rw [h1]
    change w k*(kernelFamily K hK k : ℝ → ℝ) x = _
    unfold kernelFamily
    rw [h2]
  filter_upwards [he,hterm] with x hx hx'
  rw [hx]
  exact tsum_congr hx'

theorem scaledKernelProfile_ae {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 0 < p) (K : ℝ → ℝ) (hK : MemLp K (ENNReal.ofReal p) volume)
    {q : ℝ} (hq : 1 ≤ q) :
    (scaledProfile q (kernelFamily K hK) : ProfileLp p) =ᵐ[volume]
      fun x => q^2*denomProfile q K (q⁻¹*x) := by
  have hw0 (k : ℕ) : 0 ≤ scaledCoeff q k :=
    (leadCoeff_nonneg k).trans (scaledCoeff_le_four_thirds hq k).1
  have he := weightedKernel_ae hp K hK (scaledCoeff q) (scaledCoeff_summable_bound hq).1 hw0
  filter_upwards [he] with x hx
  rw [denomProfile_scaled_pointwise (by linarith)]
  exact hx

theorem limitingKernelProfile_ae {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 0 < p) (K : ℝ → ℝ) (hK : MemLp K (ENNReal.ofReal p) volume) :
    (leadProfile (kernelFamily K hK) : ProfileLp p) =ᵐ[volume] limitingKernelProfile K :=
  weightedKernel_ae hp K hK leadCoeff leadCoeff_hasSum.summable leadCoeff_nonneg

/-- For every real p≥1 and real kernel in Lp, the concrete rational-denominator
profile has an explicit q⁻² normalized p-mass error. Applied to the oscillatory
log-cos kernel this yields denominator asymptotics once its Lp membership and
its identification as the local profile are established. -/
theorem kernel_denominator_mass_error {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (K : ℝ → ℝ) (hK : MemLp K (ENNReal.ofReal p) volume) :
    let C := ‖hK.toLp K‖
    |q^(2*p+1)*powerMass p (denomProfile q K)-powerMass p (limitingKernelProfile K)| ≤
      p*((2*Real.pi/9)*C)^(p-1)*((Real.pi^3/(270*q^2))*C) := by
  dsimp only
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  let C := ‖hK.toLp K‖
  let f := kernelFamily K hK
  have hp0 : 0 < p := by linarith
  have hf (k : ℕ) : ‖f k‖ ≤ C :=
    dilatedLp_norm_le hp0 K hK (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hbridge : powerMass p (fun x => q^2*denomProfile q K (q⁻¹*x)) = ‖scaledProfile q f‖^p := by
    rw [lp_norm_powerMass hp0]
    unfold powerMass
    apply integral_congr_ae
    filter_upwards [scaledKernelProfile_ae hp0 K hK hq] with x hx
    rw [hx]
  have hlimit : powerMass p (limitingKernelProfile K) = ‖leadProfile f‖^p := by
    rw [lp_norm_powerMass hp0]
    unfold powerMass
    apply integral_congr_ae
    filter_upwards [limitingKernelProfile_ae hp0 K hK] with x hx
    rw [hx]
  rw [hlimit]
  exact denominator_mass_error f (denomProfile q K) hp (norm_nonneg _) hq hf hbridge

/-- The denominator and limiting profiles are genuinely in Lp whenever the
kernel is, not merely formal pointwise totalized sums. -/
theorem kernel_profiles_memLp {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (K : ℝ → ℝ) (hK : MemLp K (ENNReal.ofReal p) volume) :
    MemLp (denomProfile q K) (ENNReal.ofReal p) volume ∧
    MemLp (limitingKernelProfile K) (ENNReal.ofReal p) volume := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hv := scaledKernelProfile_ae hp0 K hK hq
  have hscaled : MemLp (fun x => q^2*denomProfile q K (q⁻¹*x)) (ENNReal.ofReal p) volume :=
    (memLp_congr_ae hv).mp (Lp.memLp _)
  have hwithQ := memLp_dilation _ hscaled hq0
  have h := hwithQ.const_mul ((q^2)⁻¹)
  have he : (fun x => (q^2)⁻¹*(q^2*denomProfile q K (q⁻¹*(q*x)))) = denomProfile q K := by
    funext x
    rw [show q⁻¹*(q*x)=x by field_simp [hq0.ne']]
    field_simp [hq0.ne']
  rw [show (fun x => (q^2)⁻¹*(fun y => q^2*denomProfile q K (q⁻¹*y)) (q*x)) =
    (fun x => (q^2)⁻¹*(q^2*denomProfile q K (q⁻¹*(q*x)))) from rfl,he] at h
  exact ⟨h,(memLp_congr_ae (limitingKernelProfile_ae hp0 K hK)).mp (Lp.memLp _)⟩

/-- The original denominator mass differs from its q^(-2p-1) principal
term by an explicit q^(-2p-3) error. -/
theorem kernel_denominator_mass_unscaled_error {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (K : ℝ → ℝ) (hK : MemLp K (ENNReal.ofReal p) volume) :
    let C := ‖hK.toLp K‖
    |powerMass p (denomProfile q K)-powerMass p (limitingKernelProfile K)/q^(2*p+1)| ≤
      (p*((2*Real.pi/9)*C)^(p-1)*(Real.pi^3*C/270))/q^(2*p+3) := by
  dsimp only
  let C := ‖hK.toLp K‖
  let A := powerMass p (denomProfile q K)
  let B := powerMass p (limitingKernelProfile K)
  let e := 2*p+1
  let M := p*((2*Real.pi/9)*C)^(p-1)*(Real.pi^3*C/270)
  have hq0 : 0 < q := by linarith
  have hqe : 0 < q^e := Real.rpow_pos_of_pos hq0 _
  have he : q^(2*p+3)=q^e*q^2 := by
    rw [show 2*p+3=e+2 by unfold e; ring,Real.rpow_add hq0,Real.rpow_two]
  have h := kernel_denominator_mass_error hp hq K hK
  dsimp only at h
  change |q^e*A-B| ≤ p*((2*Real.pi/9)*C)^(p-1)*((Real.pi^3/(270*q^2))*C) at h
  change |A-B/q^e| ≤ M/q^(2*p+3)
  rw [show A-B/q^e=(q^e*A-B)/q^e by field_simp [hqe.ne'],
    abs_div,abs_of_pos hqe,he]
  calc
    _ ≤ (p*((2*Real.pi/9)*C)^(p-1)*((Real.pi^3/(270*q^2))*C))/q^e :=
      div_le_div_of_nonneg_right h hqe.le
    _ = _ := by unfold M; field_simp [hq0.ne',hqe.ne']

#print axioms kernel_profiles_memLp
#print axioms kernel_denominator_mass_unscaled_error

#print axioms memLp_dilation
#print axioms lp_norm_powerMass
#print axioms dilatedLp_norm_power
#print axioms denomProfile_scaled_pointwise
#print axioms weightedKernel_ae
#print axioms kernel_denominator_mass_error

end SineGeneralP
