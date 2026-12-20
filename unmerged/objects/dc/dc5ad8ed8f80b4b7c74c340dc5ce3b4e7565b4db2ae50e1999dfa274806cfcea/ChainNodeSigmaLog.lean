import Q484.SingleCrystal.ChainNodeSigmaCast
namespace Q484.JointCrystal
open Q484.HeightFull Q484.Height WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
set_option maxHeartbeats 900000
theorem chainNodeSigmaLog (g₂ g₃ : K) :
    let iso := (chainNodeSigmaCast (F:=F) g₂ g₃).choose
    let j := markedMapPoint (algebraMap K F) g₂ g₃
    ∀ a, iso (abscissaPoint (markedShort g₂ g₃) (algebraMap K F) a) = j a := by
  intro iso j a
  by_cases ha : a = 0
  · rw [ha,map_zero,map_zero]
    exact iso.map_zero
  have coord := (chainNodeSigmaCast (F:=F) g₂ g₃).choose_spec
  apply chainPointEqual
  · exact (map_ne_zero_iff _ iso.injective).mpr
      ((map_ne_zero_iff _ (abscissaPoint_injective _ _)).mpr ha)
  · exact (map_ne_zero_iff _ (markedMapPoint_injective _ _ _)).mpr ha
  · refine ((coord _).1.trans ?_).trans (markedMapPoint_X _ _).symm
    cases a with
    | zero => exact (map_zero (algebraMap K F)).symm
    | some x y h => rfl
  · refine ((coord _).2.trans ?_).trans (markedMapPoint_Y _ _).symm
    cases a with
    | zero => exact (map_zero (algebraMap K F)).symm
    | some x y h =>
      change 2 * algebraMap K F y = algebraMap K F (2*y)
      rw [map_mul,map_ofNat]
#print axioms chainNodeSigmaLog
end
end Q484.JointCrystal
