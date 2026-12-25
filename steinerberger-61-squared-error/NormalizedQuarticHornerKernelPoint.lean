/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerCoefficients
import NormalizedQuarticFixedDyadicInputs
import NormalizedQuarticCoarseFineMeshData
set_option warningAsError true
namespace NormalizedQuarticGap

/-- Computational-only replica. No import of scalar profile or actual
probability-measure modules, so numeric rows can replay with a small closure.
A separate theorem connects each definition to the analytic enclosure. -/
def kernelHornerD : ℤ := 1000000000000
def kernelHornerGamma : FixedEnclosure := ⟨576000000000,578000000000⟩

def kernelCorrectionHorner (n d : ℤ) : FixedEnclosure :=
  homHornerFixedScaled kernelHornerD correctionHornerQ (n*n) (d*d) correctionHornerCoeff 31 1 1

def kernelLogUnitHorner (n d : ℤ) : FixedEnclosure :=
  homHornerFixedScaled kernelHornerD logHornerQ ((n-d)^2) ((n+d)^2) logHornerCoeff 15 (n-d) (n+d)

def kernelLogDyadicHorner (n d j : ℤ) : FixedEnclosure :=
  ((kernelLogUnitHorner n d).add ((kernelLogUnitHorner 2 1).scale kernelHornerD j 1)).widen (1+(j.natAbs:ℤ))

def kernelScalarNearHorner (n d un ud j : ℤ) : FixedEnclosure :=
  ((kernelCorrectionHorner n d).add (kernelLogDyadicHorner un ud j).neg).add kernelHornerGamma.neg |>.widen 2

def kernelScalarFar (n d : ℤ) : FixedEnclosure :=
  let U := FixedEnclosure.ofFraction kernelHornerD (d*n + 2*d*d) (n*n)
  ⟨-U.hi,U.hi⟩

def kernelModeScalarHorner (m j : ℕ) : FixedEnclosure :=
  if (m : ℤ)*2^j ≤ 16*1048576 then
    kernelScalarNearHorner ((m : ℤ)*2^j) 1048576 m (fixedDyadicDen m) (fixedDyadicExp m j)
  else kernelScalarFar ((m : ℤ)*2^j) 1048576

def kernelHornerSum (f : ℕ → FixedEnclosure) : ℕ → FixedEnclosure
  | 0 => FixedEnclosure.zero
  | n+1 => (kernelHornerSum f n).add (f n)

def kernelOriginPrefixHorner (j i N : ℕ) : FixedEnclosure :=
  kernelHornerSum (fun k=>
    (kernelModeScalarHorner ((256+i)*(k+1)) j).scale kernelHornerD 4 (4*((k+1:ℕ):ℤ)^2-1)) N

def kernelOriginTailRadius (j i N : ℕ) : ℤ :=
  (FixedEnclosure.ofFraction kernelHornerD (4*1048576)
    ((2*(N:ℤ)+1)*((N+1:ℕ):ℤ)*((256+i:ℕ):ℤ)*2^j)).hi

def kernelActualOriginHorner (j i N : ℕ) : FixedEnclosure :=
  (kernelOriginPrefixHorner j i N).widen (kernelOriginTailRadius j i N)

def kernelCoarsePointHornerOK (j i : ℕ) : Prop :=
  let I := kernelActualOriginHorner j (16*i) 48
  ((max I.lo.natAbs I.hi.natAbs:ℕ):ℤ) ≤ (coarsePointCap j i : ℤ)*1000000
instance (j i : ℕ) : Decidable (kernelCoarsePointHornerOK j i) := by unfold kernelCoarsePointHornerOK; infer_instance
end NormalizedQuarticGap
