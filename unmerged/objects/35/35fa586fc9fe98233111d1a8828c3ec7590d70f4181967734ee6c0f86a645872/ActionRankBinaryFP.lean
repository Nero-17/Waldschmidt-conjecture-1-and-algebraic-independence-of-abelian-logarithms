import Q484.HeightFull.ActionRankProductsFP
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.MonoidalCategory
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} (X Y : Over S)
  [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFinitePresentation X.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] [LocallyOfFinitePresentation Y.hom]

theorem actionRankBinaryFP :
    QuasiCompact (X ⊗ Y).hom ∧ LocallyOfFinitePresentation (X ⊗ Y).hom ∧
    QuasiSeparated (X ⊗ Y).hom ∧ IsSeparated (X ⊗ Y).hom := by
  change QuasiCompact (pullback.fst X.hom Y.hom ≫ X.hom) ∧
    LocallyOfFinitePresentation (pullback.fst X.hom Y.hom ≫ X.hom) ∧
    QuasiSeparated (pullback.fst X.hom Y.hom ≫ X.hom) ∧
    IsSeparated (pullback.fst X.hom Y.hom ≫ X.hom)
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

theorem actionRankTripleFP :
    (QuasiCompact ((X ⊗ X) ⊗ X).hom ∧ LocallyOfFinitePresentation ((X ⊗ X) ⊗ X).hom ∧
      QuasiSeparated ((X ⊗ X) ⊗ X).hom ∧ IsSeparated ((X ⊗ X) ⊗ X).hom) ∧
    (QuasiCompact (X ⊗ (X ⊗ X)).hom ∧ LocallyOfFinitePresentation (X ⊗ (X ⊗ X)).hom ∧
      QuasiSeparated (X ⊗ (X ⊗ X)).hom ∧ IsSeparated (X ⊗ (X ⊗ X)).hom) := by
  obtain ⟨hc, hf, _, hs⟩ := actionRankBinaryFP X X
  exact ⟨actionRankBinaryFP (X ⊗ X) X, actionRankBinaryFP X (X ⊗ X)⟩
#print axioms actionRankBinaryFP
#print axioms actionRankTripleFP
end Q484.HeightFull
