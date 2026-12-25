/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticBoxInteger
set_option warningAsError true
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace NormalizedQuarticBox
def strongPoints : Array Int := #[-1152,-1120,-1088,-1056,-1024,-992,-960,-928,-896,-864,-832,-800,-768,-736,-704,-672,-640,-608,-576,-560,-544,-528,-512,-496,-480,-464,-448,-432,-416,-400,-384,-368,-352,-336,-320,-304,-288,-280,-272,-264,-256,-248,-240,-232,-224,-216,-208,-200,-192,-184,-176,-168,-160,-152,-144,-140,-136,-132,-128,-124,-120,-116,-112,-108,-104,-100,-96,-92,-88,-84,-80,-76,-72,-70,-68,-66,-64,-62,-60,-58,-56,-54,-52,-50,-48,-46,-44,-42,-40,-38,-36,-34,-32,-30,-28,-26,-24,-23,-22,-21,-20,-19,-18,-17,-16,-15,-14,-13,-12,-11,-10,-9,-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,76,80,84,88,92,96,100,104,108,112,116,120,124,128,132,136,140,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,272,280,288,304,320,336,352,368,384,400,416,432,448,464,480,496,512,528,544,560,576,608,640,672,704,736,768,800,832,864,896,928,960,992,1024,1056,1088,1120,1152]
def strongP2 : Array Nat := #[0,10666666,13206348,14325229,14952679,15353681,15631941,15836283,15992685,16116237,16216299,16298986,16368460,16427653,16478689,16523145,16562217]
def strongP3 : Array Nat := #[0,10285714,12803196,13917747,14543833,14944277,15222269,15426466,15582783,15706282,15806309,15888972,15958429,16017610,16068637,16113086,16152152]
def strongPsum (q n : Nat) : Nat :=
  (List.range n).foldl (fun s k=>s+pden*(4*q^2)/(4*q^2*(k+1)^2-1)) 0
theorem strongP2_correct : strongP2 = ((List.range 17).map (strongPsum 2)).toArray := by decide
theorem strongP3_correct : strongP3 = ((List.range 17).map (strongPsum 3)).toArray := by decide

def strongL (q : Nat) (a b : Int) : Nat :=
  let mn := if a≤0∧0≤b then 0 else min a.natAbs b.natAbs
  let mx := max a.natAbs b.natAbs
  let P := if q=2 then strongP2 else strongP3
  let cn := if q=2 then 582 else 59
  let cd := if q=2 then 1000 else 100
  if mx=0 then 0 else den*cn*6*P[min (mn/6) 16]!/(cd*2*mx*pden)

def strongLeft (i:Nat) : Int := strongPoints[i]!
def strongRight (i:Nat) : Int := strongPoints[i+1]!
def strongN : Nat := 240
def strongVals (q : Nat) : List (Int×Int×Nat) :=
  (List.range strongN).map fun i => (strongLeft i,strongRight i,(strongRight i-strongLeft i).natAbs*strongL q (strongLeft i) (strongRight i))

def strongBlock (q : Nat) (m : Int) (start len : Nat) : Nat :=
  let v := strongVals q
  ((v.drop start).take len).foldl (fun s (a,b,A)=>s+v.foldl (fun t (c,d,B)=>t+A*B*strongL q (m-b-d) (m-a-c)) 0) 0
end NormalizedQuarticBox
