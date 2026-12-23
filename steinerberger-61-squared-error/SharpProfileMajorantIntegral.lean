/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter intervalIntegral
namespace SharpGrouping

/-- A common three-region majorant for the grouped p-power profile
difference and the bounded-Lipschitz test displacement. -/
def sharpProfileMajorant (p D n x : ℝ) : ℝ :=
  if |x|≤1 then (D^p/n)*|x|^(-(1/2):ℝ)
  else if |x|≤n then (1/n)*|x|^(1-p)
  else |x|^(-p)

theorem sharpProfileMajorant_even (p D n : ℝ) : Function.Even (sharpProfileMajorant p D n) := by
  intro x
  simp [sharpProfileMajorant]

theorem sharpProfileMajorant_nonneg (p D n x : ℝ) (hD : 0≤D) (hn : 0<n) :
    0≤sharpProfileMajorant p D n x := by
  unfold sharpProfileMajorant
  split_ifs <;> positivity

private theorem sharpProfileMajorant_on_small (p D n : ℝ) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    sharpProfileMajorant p D n x=(D^p/n)*x^(-(1/2):ℝ) := by
  unfold sharpProfileMajorant
  rw [abs_of_nonneg hx.1,if_pos hx.2]

private theorem sharpProfileMajorant_on_mid (p D n : ℝ) (x : ℝ) (hx : x∈Ioc (1:ℝ) n) :
    sharpProfileMajorant p D n x=(1/n)*x^(1-p) := by
  unfold sharpProfileMajorant
  rw [abs_of_pos (by linarith [hx.1]),if_neg (not_le_of_gt hx.1),if_pos hx.2]

private theorem sharpProfileMajorant_on_far (p D n : ℝ) (hn : 1≤n) (x : ℝ) (hx : x∈Ioi n) :
    sharpProfileMajorant p D n x=x^(-p) := by
  have hx1 : 1<x := hn.trans_lt hx
  unfold sharpProfileMajorant
  rw [abs_of_pos (by linarith),if_neg (not_le_of_gt hx1),if_neg (not_le_of_gt hx)]

theorem sharpProfileMajorant_integrable (p D n : ℝ) (hp : 1<p) (hn : 1≤n) :
    Integrable (sharpProfileMajorant p D n) := by
  have hsmall : IntegrableOn (sharpProfileMajorant p D n) (Icc (0:ℝ) 1) volume := by
    have h : IntegrableOn (fun x : ℝ=>(D^p/n)*x^(-(1/2):ℝ)) (Icc (0:ℝ) 1) volume := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ)≤1)).1
      exact (intervalIntegrable_rpow' (a:=0) (b:=1) (r:=-(1/2:ℝ)) (by norm_num)).const_mul _
    exact h.congr_fun (fun x hx => (sharpProfileMajorant_on_small p D n x hx).symm) measurableSet_Icc
  have hmid : IntegrableOn (sharpProfileMajorant p D n) (Ioc (1:ℝ) n) volume := by
    have h : IntegrableOn (fun x : ℝ=>(1/n)*x^(1-p)) (Ioc (1:ℝ) n) volume := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hn).1
      exact (intervalIntegrable_rpow (a:=1) (b:=n) (r:=1-p)
        (Or.inr (by rw [uIcc_of_le hn]; simp))).const_mul _
    exact h.congr_fun (fun x hx => (sharpProfileMajorant_on_mid p D n x hx).symm) measurableSet_Ioc
  have hfar : IntegrableOn (sharpProfileMajorant p D n) (Ioi n) volume := by
    apply (integrableOn_Ioi_rpow_of_lt (by linarith : -p< -1) (by linarith : 0<n)).congr_fun
    · exact fun x hx => (sharpProfileMajorant_on_far p D n hn x hx).symm
    · exact measurableSet_Ioi
  have hpos : IntegrableOn (sharpProfileMajorant p D n) (Ici (0:ℝ)) volume := by
    have he : Icc (0:ℝ) 1 ∪ Ioc 1 n ∪ Ioi n = Ici 0 := by
      ext x
      simp only [mem_union,mem_Icc,mem_Ioc,mem_Ioi,mem_Ici]
      constructor
      · rintro ((h|h)|h) <;> linarith
      · intro h
        by_cases hx1 : x≤1
        · exact Or.inl (Or.inl ⟨h,hx1⟩)
        · by_cases hxn : x≤n
          · exact Or.inl (Or.inr ⟨lt_of_not_ge hx1,hxn⟩)
          · exact Or.inr (lt_of_not_ge hxn)
    rw [←he]
    exact (hsmall.union hmid).union hfar
  have hneg := hpos.comp_neg
  rw [Set.neg_Ici,neg_zero] at hneg
  have he : (fun x => sharpProfileMajorant p D n (-x))=sharpProfileMajorant p D n :=
    funext (sharpProfileMajorant_even p D n)
  rw [he] at hneg
  rw [←integrableOn_univ,←Set.Ici_union_Iic (a:=(0:ℝ))]
  exact hpos.union hneg

theorem sharpProfileMajorant_positive_integral (p D n : ℝ) (hp : 1<p) (hp2 : p≠2) (hn : 1≤n) :
    (∫ x in Ioi (0:ℝ),sharpProfileMajorant p D n x)=
      2*D^p/n+(n^(2-p)-1)/((2-p)*n)+n^(1-p)/(p-1) := by
  have hI (s : Set ℝ) : IntegrableOn (sharpProfileMajorant p D n) s volume :=
    (sharpProfileMajorant_integrable p D n hp hn).integrableOn
  have hsmall : (∫ x in Ioc (0:ℝ) 1,sharpProfileMajorant p D n x)=2*D^p/n := by
    rw [show (∫ x in Ioc (0:ℝ) 1,sharpProfileMajorant p D n x)=
        ∫ x in Ioc (0:ℝ) 1,(D^p/n)*x^(-(1/2):ℝ) by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact sharpProfileMajorant_on_small p D n x ⟨hx.1.le,hx.2⟩]
    rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num : -1< -(1/2:ℝ)))]
    norm_num [Real.zero_rpow (by norm_num : -(1/2:ℝ)+1≠0)]
    ring
  have hmid : (∫ x in Ioc (1:ℝ) n,sharpProfileMajorant p D n x)=
      (n^(2-p)-1)/((2-p)*n) := by
    rw [show (∫ x in Ioc (1:ℝ) n,sharpProfileMajorant p D n x)=
        ∫ x in Ioc (1:ℝ) n,(1/n)*x^(1-p) by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact sharpProfileMajorant_on_mid p D n x hx]
    rw [←intervalIntegral.integral_of_le hn,intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by intro h;apply hp2;linarith,by rw [uIcc_of_le hn];simp⟩),
      show 1-p+1=2-p by ring,Real.one_rpow]
    field_simp [show n≠0 by linarith,show 2-p≠0 by intro h;apply hp2;linarith]
  have hfar : (∫ x in Ioi n,sharpProfileMajorant p D n x)=n^(1-p)/(p-1) := by
    rw [show (∫ x in Ioi n,sharpProfileMajorant p D n x)=∫ x in Ioi n,x^(-p) by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact sharpProfileMajorant_on_far p D n hn x hx]
    rw [integral_Ioi_rpow_of_lt (by linarith : -p< -1) (by linarith : 0<n),
      show -p+1=1-p by ring]
    field_simp [show p-1≠0 by linarith,show 1-p≠0 by linarith]
    ring
  have hset1 : Ioc (0:ℝ) 1 ∪ Ioc 1 n = Ioc 0 n := by
    ext x
    simp only [mem_union,mem_Ioc]
    constructor
    · rintro (h|h)
      · exact ⟨h.1,h.2.trans hn⟩
      · exact ⟨by linarith [h.1],h.2⟩
    · intro h
      by_cases h1 : x≤1
      · exact Or.inl ⟨h.1,h1⟩
      · exact Or.inr ⟨lt_of_not_ge h1,h.2⟩
  have hset2 : Ioc (0:ℝ) n ∪ Ioi n=Ioi 0 := by
    ext x
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h) <;> linarith
    · intro h
      by_cases ht : x≤n
      · exact Or.inl ⟨h,ht⟩
      · exact Or.inr (lt_of_not_ge ht)
  have hd1 : Disjoint (Ioc (0:ℝ) 1) (Ioc 1 n) := Set.disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx.2 hy.1
  have hd2 : Disjoint (Ioc (0:ℝ) n) (Ioi n) := Set.disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx.2 hy
  rw [←hset2,setIntegral_union hd2 measurableSet_Ioi (hI _) (hI _),
    ←hset1,setIntegral_union hd1 measurableSet_Ioc (hI _) (hI _),hsmall,hmid,hfar]

theorem sharpProfileMajorant_integral (p D n : ℝ) (hp : 1<p) (hp2 : p≠2) (hn : 1≤n) :
    (∫ x,sharpProfileMajorant p D n x)=
      2*(2*D^p/n+(n^(2-p)-1)/((2-p)*n)+n^(1-p)/(p-1)) := by
  have hneg : (∫ x in Iio (0:ℝ),sharpProfileMajorant p D n x)=
      ∫ x in Ioi (0:ℝ),sharpProfileMajorant p D n x := by
    rw [←MeasureTheory.integral_indicator measurableSet_Iio,←MeasureTheory.integral_indicator measurableSet_Ioi,
      ←integral_neg_eq_self ((Iio (0:ℝ)).indicator (sharpProfileMajorant p D n)) volume]
    apply MeasureTheory.integral_congr_ae
    apply Eventually.of_forall
    intro x
    change (Iio (0:ℝ)).indicator (sharpProfileMajorant p D n) (-x)=
      (Ioi (0:ℝ)).indicator (sharpProfileMajorant p D n) x
    by_cases hx : 0<x
    · rw [indicator_of_mem (show -x∈Iio (0:ℝ) from neg_lt_zero.mpr hx),
        indicator_of_mem (show x∈Ioi (0:ℝ) from hx),sharpProfileMajorant_even]
    · rw [indicator_of_notMem (show -x∉Iio (0:ℝ) from fun h => hx (neg_lt_zero.mp h)),
        indicator_of_notMem (show x∉Ioi (0:ℝ) from hx)]
  have hall := integral_add_compl (s:=Iic (0:ℝ)) measurableSet_Iic
    (sharpProfileMajorant_integrable p D n hp hn)
  rw [compl_Iic,integral_Iic_eq_integral_Iio,hneg,sharpProfileMajorant_positive_integral p D n hp hp2 hn] at hall
  rw [←hall]
  ring

/-- The majorant has the exact noncritical sharp rate. -/
theorem sharpProfileMajorant_integral_le (p D n : ℝ) (hp : 1<p) (hp2 : p≠2)
    (hD : 0≤D) (hn : 1≤n) :
    (∫ x,sharpProfileMajorant p D n x)≤
      2*(2*D^p+1/|2-p|+1/(p-1))*(if p<2 then n^(1-p) else n⁻¹) := by
  rw [sharpProfileMajorant_integral p D n hp hp2 hn]
  have hn0 : 0<n := by linarith
  have hDpow : 0≤D^p := Real.rpow_nonneg hD _
  by_cases hlt : p<2
  · rw [if_pos hlt,abs_of_pos (by linarith : 0<2-p)]
    have hN : n⁻¹≤n^(1-p) := by
      rw [←Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    have hmid : (n^(2-p)-1)/((2-p)*n)≤(1/(2-p))*n^(1-p) := by
      have he : n^(2-p)=n*n^(1-p) := by
        calc
          _ = n^(1+(1-p)) := by congr 1; ring
          _ = n^(1:ℝ)*n^(1-p) := Real.rpow_add hn0 _ _
          _ = _ := by rw [Real.rpow_one]
      calc
        _ ≤ n^(2-p)/((2-p)*n) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by rw [he];field_simp [hn0.ne',show 2-p≠0 by linarith]
    have hfirst : 2*D^p/n≤(2*D^p)*n^(1-p) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hN (by positivity)
    simp only [div_eq_mul_inv] at *
    nlinarith only [hmid,hfirst]
  · have hgt : 2<p := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hp2)
    rw [if_neg hlt,abs_of_neg (by linarith : 2-p<0)]
    have hN : n^(1-p)≤n⁻¹ := by
      rw [←Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    have hpow : 0≤n^(2-p) := Real.rpow_nonneg hn0.le _
    have hmid : (n^(2-p)-1)/((2-p)*n)≤(1/(p-2))*n⁻¹ := by
      have he : (n^(2-p)-1)/((2-p)*n)=(1-n^(2-p))/((p-2)*n) := by
        field_simp [hn0.ne',show 2-p≠0 by linarith,show p-2≠0 by linarith]
        ring
      rw [he]
      calc
        _ ≤ 1/((p-2)*n) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by field_simp [hn0.ne',show p-2≠0 by linarith]
    have htail : n^(1-p)/(p-1)≤n⁻¹/(p-1) := div_le_div_of_nonneg_right hN (by linarith)
    rw [show -(2-p)=p-2 by ring]
    simp only [div_eq_mul_inv] at *
    nlinarith only [hmid,htail]

/-- A p-power envelope with an integrable |x|^-1/2 singularity at the
origin and the exact inverse tail gives both three-region majorants. -/
theorem sharpProfile_models_le_majorant {p D n J t : ℝ} (_hp : 1<p) (_hD : 0≤D)
    (hn : 1≤n) (hJ : 0≤J)
    (hnear : |t|≤1 → 1≤J ∧ J^p≤D^p*|t|^(-(1/2):ℝ))
    (hfar : 1< |t| → J= |t|⁻¹) :
    min (J^(p-1)/n) (J^p)≤sharpProfileMajorant p D n t ∧
      min 1 (|t|/n)*J^p≤sharpProfileMajorant p D n t := by
  have hn0 : 0<n := by linarith
  unfold sharpProfileMajorant
  by_cases ht : |t|≤1
  · rw [if_pos ht]
    obtain ⟨hJ1,hJp⟩ := hnear ht
    have he : J^(p-1)≤J^p := Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
    refine ⟨?_,?_⟩
    · calc
        _ ≤ J^(p-1)/n := min_le_left _ _
        _ ≤ (D^p*|t|^(-(1/2):ℝ))/n := div_le_div_of_nonneg_right (he.trans hJp) hn0.le
        _ = _ := by ring
    · calc
        _ ≤ (|t|/n)*J^p := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ ≤ (1/n)*(D^p*|t|^(-(1/2):ℝ)) :=
          mul_le_mul (div_le_div_of_nonneg_right ht hn0.le) hJp (by positivity) (by positivity)
        _ = _ := by ring
  · rw [if_neg ht]
    have ht1 : 1< |t| := lt_of_not_ge ht
    have ht0 : 0< |t| := by linarith
    have hJp : J^p= |t|^(-p) := by rw [hfar ht1,←Real.rpow_neg_eq_inv_rpow]
    have hJpm : J^(p-1)= |t|^(1-p) := by
      rw [hfar ht1,←Real.rpow_neg_eq_inv_rpow,show -(p-1)=1-p by ring]
    by_cases htn : |t|≤n
    · rw [if_pos htn]
      refine ⟨?_,?_⟩
      · calc
          _ ≤ J^(p-1)/n := min_le_left _ _
          _ = _ := by rw [hJpm];ring
      · calc
          _ ≤ (|t|/n)*J^p := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = (1/n)*(|t| * |t|^(-p)) := by rw [hJp];ring
          _ = _ := by
            rw [show |t| * |t|^(-p)= |t|^(1:ℝ)*|t|^(-p) by rw [Real.rpow_one],
              ←Real.rpow_add ht0,show 1+ -p=1-p by ring]
    · rw [if_neg htn]
      exact ⟨(min_le_right _ _).trans_eq hJp,
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq
          (by rw [one_mul,hJp])⟩

#print axioms sharpProfile_models_le_majorant
#print axioms sharpProfileMajorant_integrable
#print axioms sharpProfileMajorant_integral
#print axioms sharpProfileMajorant_integral_le
end SharpGrouping
