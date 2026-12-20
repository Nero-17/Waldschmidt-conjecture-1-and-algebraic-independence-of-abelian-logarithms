import Q484.JointCrystal.Entry75ShortBaseChange
import Q484.JointCrystal.ManyPairVectorFamily
import Q484.Crystal.AffineChart
namespace Q484.JointCrystal
open Q484.Height Q484.Height.SigmaPeriods Q484.HeightFull Q484.Crystal
open WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1600000
variable {L F K R : Type} [Field L] [CharZero L] [Field F] [CharZero F]
  [DecidableEq F] [Algebra L F] [Field K] [CharZero K] [CommRing R]
  (W : WeierstrassCurve.Affine L) [W.IsElliptic]
local notation "D" => (markedShort (W.c₄/12) (W.c₆/216))
local notation "E" => (W.baseChange F)
theorem manyPairReceiveCoords (σ : F →+* K) (i : R →+* K)
    (a₁ a₃ b₂ x y b : PowerSeries R)
    (P : ((D).baseChange F).Point) (hp : P ≠ 0) (v : F)
    (h₁ : i (PowerSeries.constantCoeff a₁) = σ (E).a₁)
    (h₃ : i (PowerSeries.constantCoeff a₃) = σ (E).a₃)
    (h₂ : i (PowerSeries.constantCoeff b₂) = σ (E).b₂)
    (coords : i (PowerSeries.constantCoeff x) =
      σ (affineCoords E ((entry75ShortBaseChange W F).symm P) false) ∧
      i (PowerSeries.constantCoeff y) =
      σ (affineCoords E ((entry75ShortBaseChange W F).symm P) true) ∧
      i (PowerSeries.constantCoeff b) = σ (v - (E).a₁/2)) :
    σ (gridAffineX D P) = i (PowerSeries.constantCoeff x) + i (PowerSeries.constantCoeff b₂)/12 ∧
    σ (gridAffineY D P) = 2*i (PowerSeries.constantCoeff y) +
      i (PowerSeries.constantCoeff a₁)*i (PowerSeries.constantCoeff x) +
      i (PowerSeries.constantCoeff a₃) ∧
    σ v = i (PowerSeries.constantCoeff b) + i (PowerSeries.constantCoeff a₁)/2 := by
  rw [coords.1,coords.2.1,coords.2.2,h₁,h₃,h₂]
  cases P with
  | zero => exact (hp rfl).elim
  | some X Y h =>
    obtain ⟨_,e⟩ := entry75ShortBaseChange_symm_some W F X Y h
    rw [e]
    simp only [gridAffineX,gridAffineY,affineCoords,Bool.false_eq_true,↓reduceIte,
      map_sub,map_mul,map_add,map_div₀,map_ofNat]
    constructor
    · ring
    constructor <;> ring
#print axioms manyPairReceiveCoords
end
end Q484.JointCrystal
