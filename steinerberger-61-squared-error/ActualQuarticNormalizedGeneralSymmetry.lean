/- SPDX-License-Identifier: MIT -/
import ActualQuarticNormalizedFiniteSymmetry
set_option warningAsError true
noncomputable section
open MeasureTheory Finset Set
namespace SineResonance
open SineSquareTail SingleModeSuperquadratic Stein61Rate

def modeEvenCoefficient (Q h j m : ℕ) : ℝ :=
  if (m*h)%Q=0 then 1/2 else Real.sin ((2*(j:ℝ)+1)*modeAngle Q h m)/(2*Real.sin (modeAngle Q h m))
def modeOddCoefficient (Q h j m : ℕ) : ℝ :=
  if (m*h)%Q=0 then 0 else Real.cos ((2*(j:ℝ)+1)*modeAngle Q h m)/(2*Real.sin (modeAngle Q h m))

theorem modeCorrection_even_odd (Q h j m : ℕ) (y : ℝ) :
    modeMicroscopicCorrection Q h j m y =
      modeEvenCoefficient Q h j m*modeCos m y+modeOddCoefficient Q h j m*modeSin m y := by
  unfold modeMicroscopicCorrection modeEvenCoefficient modeOddCoefficient
  by_cases hr : (m*h)%Q=0
  · simp [hr,modeCos]
    ring
  · simp only [hr,if_false]
    unfold modeAngle modeCos modeSin
    rw [show (2*(j:ℝ)+1)*Real.pi*(((m*h)%Q:ℕ):ℝ)/(Q:ℝ)=(2*(j:ℝ)+1)*(Real.pi*(((m*h)%Q:ℕ):ℝ)/(Q:ℝ)) by ring]
    rw [Real.sin_add,add_div]
    ring

theorem modeEvenCoefficient_complement (Q h j m : ℕ) (hQ : 0<Q) (hj : j<Q) :
    modeEvenCoefficient Q h j m+modeEvenCoefficient Q h (Q-1-j) m=
      if (m*h)%Q=0 then 1 else 0 := by
  unfold modeEvenCoefficient
  by_cases hr : (m*h)%Q=0
  · norm_num [hr]
  · simp only [hr,if_false]
    have hQ' : (Q:ℝ)≠0 := by exact_mod_cast hQ.ne'
    have he : (2*((Q-1-j:ℕ):ℝ)+1)*modeAngle Q h m =
        -((2*(j:ℝ)+1)*modeAngle Q h m)+(((m*h)%Q:ℕ):ℝ)*(2*Real.pi) := by
      rw [Nat.cast_sub (by omega : j≤Q-1),Nat.cast_sub (by omega : 1≤Q)]
      push_cast
      unfold modeAngle
      field_simp [hQ']
      ring
    rw [he,Real.sin_add_nat_mul_two_pi,Real.sin_neg,neg_div]
    ring

theorem finiteProfile_cube_general_integrable (R : Finset ℕ) (b : ℕ→ℝ)
    (hR : ∀m∈R,0<m) (Q h j m : ℕ) :
    Integrable (fun y=>finiteResProfile R b y^3*modeMicroscopicCorrection Q h j m y) := by
  have hi₁ := finiteProfile_cube_bounded_integrable R b hR (modeCos m)
    (by unfold modeCos; fun_prop) 1 (fun _=>Real.abs_cos_le_one _)
  have hi₂ := finiteProfile_cube_bounded_integrable R b hR (modeSin m)
    (by unfold modeSin; fun_prop) 1 (fun _=>Real.abs_sin_le_one _)
  apply ((hi₁.const_mul (modeEvenCoefficient Q h j m)).add (hi₂.const_mul (modeOddCoefficient Q h j m))).congr
  filter_upwards with y
  rw [modeCorrection_even_odd]
  change modeEvenCoefficient Q h j m*(finiteResProfile R b y^3*modeCos m y)+
    modeOddCoefficient Q h j m*(finiteResProfile R b y^3*modeSin m y)=_
  ring

theorem finiteProfile_cube_general_integral (R : Finset ℕ) (b : ℕ→ℝ)
    (hR : ∀m∈R,0<m) (Q h j m : ℕ) :
    (∫ y,finiteResProfile R b y^3*modeMicroscopicCorrection Q h j m y) =
      modeEvenCoefficient Q h j m*(∫ y,finiteResProfile R b y^3*modeCos m y) := by
  have hi₁ := finiteProfile_cube_bounded_integrable R b hR (modeCos m)
    (by unfold modeCos; fun_prop) 1 (fun _=>Real.abs_cos_le_one _)
  have hi₂ := finiteProfile_cube_bounded_integrable R b hR (modeSin m)
    (by unfold modeSin; fun_prop) 1 (fun _=>Real.abs_sin_le_one _)
  have he : (fun y=>finiteResProfile R b y^3*modeMicroscopicCorrection Q h j m y)=
      (fun y=>modeEvenCoefficient Q h j m*(finiteResProfile R b y^3*modeCos m y)+
        modeOddCoefficient Q h j m*(finiteResProfile R b y^3*modeSin m y)) := by
    funext y; rw [modeCorrection_even_odd]; ring
  rw [he,integral_add (hi₁.const_mul _) (hi₂.const_mul _),integral_const_mul,
    integral_const_mul,finiteProfile_cube_sin_zero,mul_zero,add_zero]

theorem quarticLocalCorrection_general (S : Finset ℕ) (b : ℕ→ℝ) (Q h j : ℕ)
    (hS : ∀m∈S,0<m) :
    quarticLocalCorrection S b Q h j =
      -4*∑ m∈S,modeEvenCoefficient Q h j m*b m*
        (∫ y,finiteResProfile (resonantModes S Q h) b y^3*modeCos m y) := by
  let R := resonantModes S Q h
  have hR (m : ℕ) (hm : m∈R) : 0<m := hS m (Finset.mem_filter.mp hm).1
  unfold quarticLocalCorrection
  simp_rw [actual_microscopic_sum_eq]
  change (∫ y,4*(-finiteResProfile R b y)^3*(∑ m∈S,b m*modeMicroscopicCorrection Q h j m y))=_
  rw [show (fun y=>4*(-finiteResProfile R b y)^3*(∑ m∈S,b m*modeMicroscopicCorrection Q h j m y)) =
    (fun y=> -4*∑ m∈S,b m*(finiteResProfile R b y^3*modeMicroscopicCorrection Q h j m y)) by
      funext y
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      apply sum_congr rfl
      intro m hm
      ring]
  rw [integral_const_mul,integral_finsetSum S (fun m _=> (finiteProfile_cube_general_integrable R b hR Q h j m).const_mul (b m))]
  simp_rw [integral_const_mul,finiteProfile_cube_general_integral R b hR Q h j]
  congr 1
  apply sum_congr rfl
  intro m _
  ring

theorem quarticLocalCorrection_general_complement (S : Finset ℕ) (b : ℕ→ℝ) (Q h j : ℕ)
    (hQ : 0<Q) (hj : j<Q) (hS : ∀m∈S,0<m) :
    quarticLocalCorrection S b Q h j+quarticLocalCorrection S b Q h (Q-1-j)= -resonantMass S b Q h := by
  rw [quarticLocalCorrection_general S b Q h j hS,quarticLocalCorrection_general S b Q h (Q-1-j) hS,
    ←mul_add,←sum_add_distrib]
  have he : (∑ m∈S,(modeEvenCoefficient Q h j m*b m*(∫ y,finiteResProfile (resonantModes S Q h) b y^3*modeCos m y)+
    modeEvenCoefficient Q h (Q-1-j) m*b m*(∫ y,finiteResProfile (resonantModes S Q h) b y^3*modeCos m y)))=
    ∑ m∈resonantModes S Q h,b m*(∫ y,finiteResProfile (resonantModes S Q h) b y^3*modeCos m y) := by
    unfold resonantModes
    rw [sum_filter]
    apply sum_congr rfl
    intro m hm
    rw [←add_mul,←add_mul,modeEvenCoefficient_complement Q h j m hQ hj]
    split <;> simp_all
  rw [he,resonant_sum_eq_mass S b Q h hS]
  ring

theorem finiteNormalizedQuarticLP_any_residue_complement (sum : Bool) (S : Finset ℕ)
    (b : ℕ→ℝ) (Q j : ℕ) (hQ : 0<Q) (hj : j<Q) (hS : ∀m∈S,0<m)
    (hC : 0<gridTotalAtomMass S b Q 4) :
    LPOptimal sum (rationalGrid Q) (gridNormalizedMassCorrection S b Q j 4)
      (∑ r∈rationalGrid Q,gridNormalizedFirstMoment S b Q 4 r) =
    LPOptimal sum (rationalGrid Q) (gridNormalizedMassCorrection S b Q (Q-1-j) 4)
      (∑ r∈rationalGrid Q,gridNormalizedFirstMoment S b Q 4 r) := by
  have h (r : ℝ) : gridMassCorrection S b Q j 4 r+gridMassCorrection S b Q (Q-1-j) 4 r= -gridAtomMass S b Q 4 r := by
    rw [gridMassCorrection_quartic,gridMassCorrection_quartic,gridAtomMass_eq_resonantMass]
    exact quarticLocalCorrection_general_complement S b Q (gridRootIndex Q r) j hQ hj hS
  have hsum : (∑ t∈rationalGrid Q,gridMassCorrection S b Q j 4 t)+
      (∑ t∈rationalGrid Q,gridMassCorrection S b Q (Q-1-j) 4 t)= -gridTotalAtomMass S b Q 4 := by
    rw [←Finset.sum_add_distrib]
    simp_rw [h]
    rw [Finset.sum_neg_distrib]
    rfl
  apply LPOptimal_eq_of_c_neg
  intro r _
  unfold gridNormalizedMassCorrection
  let C := gridTotalAtomMass S b Q 4
  have hC' : C≠0 := hC.ne'
  change _ / C= -(_ / C)
  field_simp
  nlinarith [congrArg (fun x : ℝ=>x*gridTotalAtomMass S b Q 4) (h r),
    congrArg (fun x : ℝ=>x*gridAtomMass S b Q 4 r) hsum]
#print axioms finiteNormalizedQuarticLP_any_residue_complement
end SineResonance
