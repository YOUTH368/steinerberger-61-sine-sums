/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticListSumBridge
import Mathlib.Tactic
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
/-- Proposed exact outward point caps at 17 coarse points in each dyadic
band; an independent integer comparison with actual fixed-point values is
required before these can bound the real origin profile. -/
def coarsePointRow0 : Array Nat := #[17916019, 17593250, 17299872, 17031586, 16784916, 16557025, 16345564, 16148579, 15964422, 15791697, 15629213, 15475945, 15331005, 15193623, 15063125, 14938917, 14820476]
def coarsePointRow1 : Array Nat := #[14820476, 14599092, 14395834, 14208181, 14034083, 13871850, 13720080, 13577594, 13443395, 13316632, 13196574, 13082589, 12974127, 12870708, 12771907, 12677352, 12586710]
def coarsePointRow2 : Array Nat := #[12586710, 12416020, 12257823, 12110489, 11972676, 11843274, 11721351, 11606116, 11496898, 11393117, 11294274, 11199932, 11109710, 11023273, 10940323, 10860596, 10783857]
def coarsePointRow3 : Array Nat := #[10783857, 10638517, 10502855, 10375684, 10256019, 10143038, 10036042, 9934438, 9837716, 9745432, 9657202, 9572688, 9491594, 9413654, 9338637, 9266331, 9196550]
def coarsePointRow4 : Array Nat := #[9196550, 9063901, 8939523, 8822451, 8711879, 8607127, 8507616, 8412849, 8322396, 8235884, 8152985, 8073410, 7996905, 7923242, 7852218, 7783652, 7717379]
def coarsePointRow5 : Array Nat := #[7717379, 7591138, 7472468, 7360515, 7254563, 7154003, 7058315, 6967050, 6879821, 6796286, 6716148, 6639142, 6565034, 6493615, 6424698, 6358115, 6293714]
def coarsePointRow6 : Array Nat := #[6293714, 6170921, 6055364, 5946243, 5842887, 5744723, 5651259, 5562074, 5476796, 5395103, 5316711, 5241368, 5168849, 5098956, 5031508, 4966344, 4903317]
def coarsePointRow7 : Array Nat := #[4903317, 4783161, 4670117, 4563411, 4462392, 4366503, 4275267, 4188269, 4105149, 4025590, 3949312, 3876067, 3805635, 3737819, 3672440, 3609338, 3548368]
def coarsePointRow8 : Array Nat := #[3548368, 3432310, 3323343, 3220694, 3123707, 3031821, 2944553, 2861484, 2782249, 2706525, 2634031, 2564516, 2497757, 2433555, 2371733, 2312131, 2254607]
def coarsePointRow9 : Array Nat := #[2254607, 2145282, 2042863, 1946608, 1855896, 1770202, 1689075, 1612123, 1539000, 1469401, 1403048, 1339695, 1279116, 1221107, 1165486, 1112085, 1060758]
def coarsePointRow10 : Array Nat := #[1060758, 963808, 873738, 789831, 711491, 638203, 569532, 504998, 444248, 386974, 332863, 281746, 233328, 187457, 143957, 102671, 63457]
def coarsePointRow11 : Array Nat := #[63457, 17712, 83591, 143388, 197629, 246953, 291835, 332684, 369859, 403673, 434402, 462287, 487325, 510173, 530479, 549004, 565234]
def coarsePointRow12 : Array Nat := #[565234, 592714, 613849, 629419, 640069, 645840, 648334, 646709, 642784, 635342, 626306, 614313, 600242, 585598, 568430, 549783, 529863]
def coarsePointRow13 : Array Nat := #[529863, 488946, 443191, 397439, 348455, 298449, 251345, 202392, 153957, 106629, 64963, 22630, 36868, 74501, 109658, 141913, 170829]
def coarsePointRow14 : Array Nat := #[170829, 217856, 248810, 267072, 271109, 258605, 230962, 180558, 120279, 55829, 36330, 90841, 134158, 163797, 179058, 180852, 171275]
def coarsePointRow15 : Array Nat := #[171275, 161025, 100598, 28909, 85216, 127813, 141792, 126174, 86910, 34946, 54111, 92093, 109658, 103943, 77748, 38505, 34683]
def coarsePointRow (j : ℕ) : Array Nat := (#[coarsePointRow0, coarsePointRow1, coarsePointRow2, coarsePointRow3, coarsePointRow4, coarsePointRow5, coarsePointRow6, coarsePointRow7, coarsePointRow8, coarsePointRow9, coarsePointRow10, coarsePointRow11, coarsePointRow12, coarsePointRow13, coarsePointRow14, coarsePointRow15])[j]!
def coarsePointCap (j i : ℕ) : ℕ := (coarsePointRow j)[i]!
/-- On each coarse cell, split into 8 fine cells. Use minimum of the
outward left and right endpoint Lipschitz envelopes. -/
def coarseFineDen (i : ℕ) : ℕ := 8*(16+i/8)
def coarseFineLeft (j i : ℕ) : ℕ := coarsePointCap j (i/8)*coarseFineDen i+2*(i%8+1)*1000000
def coarseFineRight (j i : ℕ) : ℕ := coarsePointCap j (i/8+1)*coarseFineDen i+2*(8-i%8)*1000000
def coarseFineCap (j i : ℕ) : ℕ := (min (coarseFineLeft j i) (coarseFineRight j i)+coarseFineDen i-1)/coarseFineDen i
def coarseFineRowSum (j : ℕ) : ℕ :=
  (List.range 128).foldl (fun s i=>s+(coarseFineCap j i)^4*(257+2*i)) 0
theorem coarseFineRowSum0 : coarseFineRowSum 0 = 3180704241580164133196744900541262 := by decide
theorem coarseFineRowSum1 : coarseFineRowSum 1 = 1598728885622770008064802755021276 := by decide
theorem coarseFineRowSum2 : coarseFineRowSum 2 = 855560508934192472768576719802366 := by decide
theorem coarseFineRowSum3 : coarseFineRowSum 3 = 459066804378847499075811134525018 := by decide
theorem coarseFineRowSum4 : coarseFineRowSum 4 = 235475784608452971116173823406556 := by decide
theorem coarseFineRowSum5 : coarseFineRowSum 5 = 110294804683326405295401111896656 := by decide
theorem coarseFineRowSum6 : coarseFineRowSum 6 = 44586878516139136185109276194124 := by decide
theorem coarseFineRowSum7 : coarseFineRowSum 7 = 14302641016999256151710932461908 := by decide
theorem coarseFineRowSum8 : coarseFineRowSum 8 = 3152188347322057219288943817676 := by decide
theorem coarseFineRowSum9 : coarseFineRowSum 9 = 346977872802696646919827132900 := by decide
theorem coarseFineRowSum10 : coarseFineRowSum 10 = 8001196900946026072495990887 := by decide
theorem coarseFineRowSum11 : coarseFineRowSum 11 = 2148237720146590397874937262 := by decide
theorem coarseFineRowSum12 : coarseFineRowSum 12 = 8155623278573570293084842448 := by decide
theorem coarseFineRowSum13 : coarseFineRowSum 13 = 578855293487505045575571358 := by decide
theorem coarseFineRowSum14 : coarseFineRowSum 14 = 126092442399029320498529799 := by decide
theorem coarseFineRowSum15 : coarseFineRowSum 15 = 15276739039888865963153096 := by decide
def coarseFineExpected (j : ℕ) : Nat := #[3180704241580164133196744900541262, 1598728885622770008064802755021276, 855560508934192472768576719802366, 459066804378847499075811134525018, 235475784608452971116173823406556, 110294804683326405295401111896656, 44586878516139136185109276194124, 14302641016999256151710932461908, 3152188347322057219288943817676, 346977872802696646919827132900, 8001196900946026072495990887, 2148237720146590397874937262, 8155623278573570293084842448, 578855293487505045575571358, 126092442399029320498529799, 15276739039888865963153096][j]!
theorem coarseFineRowSum_eq (j : ℕ) (hj : j<16) :
    coarseFineRowSum j = coarseFineExpected j := by
  interval_cases j
  · exact coarseFineRowSum0
  · exact coarseFineRowSum1
  · exact coarseFineRowSum2
  · exact coarseFineRowSum3
  · exact coarseFineRowSum4
  · exact coarseFineRowSum5
  · exact coarseFineRowSum6
  · exact coarseFineRowSum7
  · exact coarseFineRowSum8
  · exact coarseFineRowSum9
  · exact coarseFineRowSum10
  · exact coarseFineRowSum11
  · exact coarseFineRowSum12
  · exact coarseFineRowSum13
  · exact coarseFineRowSum14
  · exact coarseFineRowSum15
def coarseFineNumerator : ℕ :=
  (List.range 16).foldl (fun s j=>s+coarseFineExpected j*2^(2*j)) 0
def coarseFineDenominator : ℕ := 2*128^2*1000000^4*4096^2
theorem coarseFineNum_exact : coarseFineNumerator = 1183697007650222506366382273205409054 := by decide
theorem coarseFineDen_exact : coarseFineDenominator = 549755813888000000000000000000000000 := by decide
theorem coarseFineTotalCap : 100*coarseFineNumerator < 219*coarseFineDenominator := by
  rw [coarseFineNum_exact,coarseFineDen_exact]
  decide
#print axioms coarseFineRowSum_eq
#print axioms coarseFineTotalCap
end NormalizedQuarticGap
