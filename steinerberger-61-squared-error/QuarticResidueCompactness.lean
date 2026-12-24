/- SPDX-License-Identifier: MIT -/
import QuarticCompatibleResidues
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Discrete
set_option warningAsError true
noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace QuarticProfiniteTransfer

abbrev ResidueGrid := ∀ M:ℕ, Fin (modulus M)

def residueGrid (n:ℕ) : ResidueGrid := fun M => ⟨n % modulus M,Nat.mod_lt n (modulus_pos M)⟩

/-- Countable product compactness extracts a subsequence of every integer
sequence along which all the finite moduli eventually have fixed residues. -/
theorem extract_stabilized_residues (p:ℕ→ℕ) :
    ∃ r:ℕ→ℕ, CompatibleResidues r ∧ ∃ φ:ℕ→ℕ, StrictMono φ ∧
      ∀ M,∀ᶠ k in atTop, p (φ k) % modulus M=r M := by
  obtain ⟨a,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq (fun k=>residueGrid (p k))
  let r : ℕ→ℕ := fun M=>(a M).val
  have hres : ∀ M, ∀ᶠ k in atTop, p (φ k) % modulus M=r M := by
    intro M
    have hM := tendsto_pi_nhds.mp hlim M
    have hm : {a M} ∈ 𝓝 (a M) := mem_nhds_discrete.mpr (by simp)
    filter_upwards [hM.eventually hm] with k hk
    have hh : residueGrid (p (φ k)) M=a M := hk
    exact congrArg Fin.val hh
  refine ⟨r,⟨fun M=>(a M).isLt,?_⟩,φ,hφ,hres⟩
  intro M N hMN
  obtain ⟨k,hM,hN⟩ := ((hres M).and (hres N)).exists
  rw [←hN,Nat.mod_mod_of_dvd _ (modulus_dvd hMN),hM]

end QuarticProfiniteTransfer
namespace QuarticProfiniteTransfer

def coherentGrids : Set ResidueGrid :=
  {a | ∀ M N, M≤N → (a N).val % modulus M=(a M).val}

abbrev CoherentGrid := ↥coherentGrids

theorem coherentGrids_isClosed : IsClosed coherentGrids := by
  classical
  have he : coherentGrids =
      ⋂ M:ℕ, ⋂ N:ℕ, ⋂ (_:M≤N), {a:ResidueGrid | (a N).val % modulus M=(a M).val} := by
    ext a
    simp [coherentGrids]
  rw [he]
  refine isClosed_iInter fun M=>isClosed_iInter fun N=>isClosed_iInter fun _=>?_
  have hcN : Continuous (fun a:ResidueGrid => (a N).val) :=
    (continuous_of_discreteTopology : Continuous (Fin.val : Fin (modulus N)→ℕ)).comp (continuous_apply N)
  have hcM : Continuous (fun a:ResidueGrid => (a M).val) :=
    (continuous_of_discreteTopology : Continuous (Fin.val : Fin (modulus M)→ℕ)).comp (continuous_apply M)
  exact isClosed_eq ((continuous_of_discreteTopology : Continuous (fun n:ℕ=>n % modulus M)).comp hcN) hcM

instance : CompactSpace CoherentGrid := isCompact_iff_compactSpace.mp coherentGrids_isClosed.isCompact

def CoherentGrid.residues (a:CoherentGrid) : ℕ→ℕ := fun M=>(a.val M).val

theorem CoherentGrid.compatible (a:CoherentGrid) : CompatibleResidues a.residues :=
  ⟨fun M=>(a.val M).isLt,a.property⟩

def coherentOfResidues (r:ℕ→ℕ) (hr:CompatibleResidues r) : CoherentGrid :=
  ⟨fun M=>⟨r M,hr.1 M⟩,hr.2⟩

end QuarticProfiniteTransfer

#print axioms QuarticProfiniteTransfer.extract_stabilized_residues
#print axioms QuarticProfiniteTransfer.coherentGrids_isClosed
