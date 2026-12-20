import Q484.HeightFull.ModelMultiply
import Q484.HeightFull.BaseChangeKernel

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height

variable {R O : Type} [CommRing R] [CommRing O]
  (f : Spec (.of O) ⟶ Spec (.of R)) (Y : Over (Spec (.of R))) [GrpObj Y] [IsCommMonObj Y]
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem goodOpenMultiply_map (N : ℕ) :
    (Over.pullback f).map (modelMultiply Y N) =
      modelMultiply ((Over.pullback f).obj Y) N := by
  induction N with
  | zero =>
    simp only [modelMultiply, zero_smul]
    change (Over.pullback f).map (1 : Y ⟶ Y) = 1
    rw [Functor.map_one]
  | succ N ih =>
    simp only [modelMultiply, succ_nsmul]
    change (Over.pullback f).map (modelMultiply Y N * 𝟙 Y) =
      modelMultiply ((Over.pullback f).obj Y) N * 𝟙 _
    rw [Functor.map_mul, Functor.map_id, ih]

theorem goodOpenMultiply_finite (N : ℕ) [IsFinite (modelMultiply Y N).left] :
    IsFinite (modelMultiply ((Over.pullback f).obj Y) N).left := by
  rw [← goodOpenMultiply_map]
  exact MorphismProperty.of_isPullback (P := @IsFinite)
    (Q484.Spread.baseChangeSquare f (modelMultiply Y N)).flip inferInstance

theorem goodOpenMultiply_etale (N : ℕ) [Etale (modelMultiply Y N).left] :
    Etale (modelMultiply ((Over.pullback f).obj Y) N).left := by
  rw [← goodOpenMultiply_map]
  exact MorphismProperty.of_isPullback (P := @Etale)
    (Q484.Spread.baseChangeSquare f (modelMultiply Y N)).flip inferInstance

end Q484.Height
