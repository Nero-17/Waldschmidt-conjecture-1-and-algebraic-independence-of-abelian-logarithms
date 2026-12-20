import Mathlib
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false

theorem descendKernelGeometry {S : Scheme.{0}} {X Y : Over S}
    (π : X ⟶ Y) (o : Over.mk (𝟙 S) ⟶ Y)
    [Flat π.left] [QuasiCompact π.left] [IsSeparated π.left] [LocallyOfFiniteType π.left] :
    Flat (pullback π o).hom ∧ QuasiCompact (pullback π o).hom ∧
      IsSeparated (pullback π o).hom ∧ LocallyOfFiniteType (pullback π o).hom := by
  have sq := (IsPullback.of_hasPullback π o).map (Over.forget S)
  have he : (pullback.snd π o).left = (pullback π o).hom := by
    exact (Category.comp_id _).symm.trans (Over.w (pullback.snd π o))
  rw [← he]
  exact ⟨MorphismProperty.of_isPullback (P := @Flat) sq (inferInstanceAs (Flat π.left)),
    MorphismProperty.of_isPullback (P := @QuasiCompact) sq (inferInstanceAs (QuasiCompact π.left)),
    MorphismProperty.of_isPullback (P := @IsSeparated) sq (inferInstanceAs (IsSeparated π.left)),
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq (inferInstanceAs (LocallyOfFiniteType π.left))⟩

#print axioms descendKernelGeometry
end Q484.HeightFull


