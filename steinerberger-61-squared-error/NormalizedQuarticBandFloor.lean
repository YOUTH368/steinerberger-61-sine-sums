/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticWeightedBand
import NormalizedQuarticFloorWeights
import NormalizedQuarticIntervalAbs
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
namespace NormalizedQuarticBox
open SineResonance

/-- Generic integer density lower bound for a finite positive reciprocal
band mixture. Every included floor term lies below its actual coefficient;
the cutoffs guarantee the corresponding frequency is inside the band. -/
theorem weightedBand_floor_lower (S : Finset ℕ) (w : ℕ→ℝ) (B H n M cn cd : ℕ)
    (F : ℕ→ℕ) (x : ℝ) (hH : 0 < H) (hM : 0 < M) (hcd : 0 < cd)
    (hn : (n:ℝ)≤|x|) (hx : |x|≤(M:ℝ)/(H:ℝ)) (hB : |x|≤(B:ℝ))
    (hw : ∀k∈S,0≤w k) (hS : ∀i∈Finset.range n,i+1∈S)
    (hweight : ∀i∈Finset.range n,((cn:ℝ)/(cd:ℝ))*((F i:ℝ)/(pden:ℝ))≤w (i+1)) :
    ((den*cn*H*(∑ i∈Finset.range n,F i)/(cd*2*M*pden):ℕ):ℝ)/(den:ℝ) ≤
      weightedBandKernel S w B x := by
  let P : ℕ := ∑ i∈Finset.range n,F i
  have hfloor := floorDensity_le H cn cd P M hcd hM
  have hHR : 0 < (H:ℝ) := by exact_mod_cast hH
  have hMR : 0 < (M:ℝ) := by exact_mod_cast hM
  calc
    _ ≤ ((cn:ℝ)/(cd:ℝ))*((P:ℝ)/(pden:ℝ))*((H:ℝ)/(2*(M:ℝ))) := hfloor
    _ = ∑ i∈Finset.range n,
        ((cn:ℝ)/(cd:ℝ))*((F i:ℝ)/(pden:ℝ))*((H:ℝ)/(2*(M:ℝ))) := by
      unfold P
      rw [Nat.cast_sum]
      simp_rw [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_mul]
    _ ≤ ∑ i∈Finset.range n,w (i+1)*bandKernel (i+1:ℕ) B x := by
      apply Finset.sum_le_sum
      intro i hi
      have hiN : i+1≤n := Nat.succ_le_of_lt (Finset.mem_range.1 hi)
      have hiR : ((i+1:ℕ):ℝ)≤n := by exact_mod_cast hiN
      have hix : ((i+1:ℕ):ℝ)≤|x| := hiR.trans hn
      have hpos : 0 < |x| := (show 0 < ((i+1:ℕ):ℝ) by positivity).trans_le hix
      have hcoef : (H:ℝ)/(2*(M:ℝ))≤(2*|x|)⁻¹ := by
        rw [←one_div (2*|x|)]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        have h := (le_div_iff₀ hHR).1 hx
        linarith
      rw [bandKernel,if_pos ⟨hix,hB⟩]
      exact mul_le_mul (hweight i hi) hcoef (by positivity) (hw _ (hS i hi))
    _ = ∑ k∈(Finset.range n).image (fun i=>i+1),w k*bandKernel k B x := by
      rw [Finset.sum_image (fun a _ b _ hab=>Nat.add_right_cancel hab)]
    _ ≤ _ := by
      unfold weightedBandKernel
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.1 hk
        exact hS i hi
      · intro k hk _
        exact mul_nonneg (hw k hk) (bandKernel_nonneg _ _ _)

/-- Downward-rounded q2 density on an integer interval's H-grid. All true
weight inequalities are explicit; the computation is the R29 lower. -/
theorem q2_interval_lower (S : Finset ℕ) (w : ℕ→ℝ) (B H : ℕ)
    (a b : ℤ) (x : ℝ) (hH : 0 < H)
    (ha : (a:ℝ)/(H:ℝ)≤x) (hb : x≤(b:ℝ)/(H:ℝ)) (hB : |x|≤(B:ℝ))
    (hw : ∀k∈S,0≤w k)
    (hS : ∀i∈Finset.range (minAbsInt a b/H),i+1∈S)
    (hweight : ∀i∈Finset.range (minAbsInt a b/H),(56/100:ℝ)/((i+1:ℕ):ℝ)^2≤w (i+1)) :
    (lower H 56 100 a b:ℝ)/(den:ℝ)≤weightedBandKernel S w B x := by
  unfold lower
  change ((if maxAbsInt a b=0 then 0 else
    den*56*H*pSum (minAbsInt a b/H)/(100*2*maxAbsInt a b*pden) : ℕ):ℝ)/ (den:ℝ) ≤ _
  split
  · simp only [Nat.cast_zero,zero_div]
    exact weightedBandKernel_nonneg S w B x hw
  · rename_i hM
    obtain ⟨hn,hx⟩ := interval_abs_scaled a b H hH x ha hb
    rw [pSum_eq_finset]
    apply weightedBand_floor_lower S w B H (minAbsInt a b/H) (maxAbsInt a b) 56 100
      (fun i=>pden/(i+1)^2) x hH (Nat.pos_of_ne_zero hM) (by decide) hn hx hB hw hS
    intro i hi
    have hh := mul_le_mul_of_nonneg_left (floorWeight2 i) (by norm_num : (0:ℝ)≤56/100)
    exact hh.trans (by simpa only [mul_one_div] using hweight i hi)

/-- Downward-rounded compressed q3 density; q3P table is linked to the
exact rational floor sums by a kernel-checked equality. -/
theorem q3_interval_lower (S : Finset ℕ) (w : ℕ→ℝ) (B : ℕ)
    (a b : ℤ) (x : ℝ)
    (ha : (a:ℝ)/3≤x) (hb : x≤(b:ℝ)/3) (hB : |x|≤(B:ℝ))
    (hn0 : minAbsInt a b/3<131)
    (hw : ∀k∈S,0≤w k)
    (hS : ∀i∈Finset.range (minAbsInt a b/3),i+1∈S)
    (hweight : ∀i∈Finset.range (minAbsInt a b/3),(59/100:ℝ)*36/(36*((i+1:ℕ):ℝ)^2-1)≤w (i+1)) :
    (q3lower a b:ℝ)/(den:ℝ)≤weightedBandKernel S w B x := by
  unfold q3lower
  change ((if maxAbsInt a b=0 then 0 else
    den*59*3*q3P[minAbsInt a b/3]!/(100*2*maxAbsInt a b*pden) : ℕ):ℝ)/(den:ℝ) ≤ _
  split
  · simp only [Nat.cast_zero,zero_div]
    exact weightedBandKernel_nonneg S w B x hw
  · rename_i hM
    obtain ⟨hn,hx⟩ := interval_abs_scaled a b 3 (by decide) x ha hb
    rw [q3P_lookup _ hn0,q3Psum_eq_finset]
    apply weightedBand_floor_lower S w B 3 (minAbsInt a b/3) (maxAbsInt a b) 59 100
      (fun i=>pden*36/(36*(i+1)^2-1)) x (by decide) (Nat.pos_of_ne_zero hM) (by decide)
      hn hx hB hw hS
    intro i hi
    have hh := mul_le_mul_of_nonneg_left (floorWeight3 i) (by norm_num : (0:ℝ)≤59/100)
    exact hh.trans (by simpa only [mul_div_assoc] using hweight i hi)

#print axioms weightedBand_floor_lower
#print axioms q2_interval_lower
#print axioms q3_interval_lower
end NormalizedQuarticBox
