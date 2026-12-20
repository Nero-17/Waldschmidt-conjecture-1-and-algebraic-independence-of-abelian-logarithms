import Q484.HeightComplex.SchemePeriodBasis
import Q484.Readout.Tower
import Q484.AddChange.BaseChange
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Readout
open Q484.Height WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1800000
variable {K M L : Type} [Field K] [Field M] [Field L]
  [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L]
  [Algebra K ℂ] [Algebra M ℂ] [Algebra L ℂ]
  [IsScalarTower K M ℂ] [IsScalarTower K L ℂ] [IsScalarTower M L ℂ]
  [DecidableEq M] [DecidableEq L]
  (W : WeierstrassCurve.Affine K)
  (B : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B]

theorem markedTowerChange (b : schemePoints B (Over.mk (fieldSpecMap K M))) :
    restrictPoints B (changeArrow (IsScalarTower.toAlgHom K L ℂ)) (towerPoints K M L B b) =
    restrictPoints B (changeArrow (IsScalarTower.toAlgHom K M ℂ)) b := by
  have h : changeArrow (IsScalarTower.toAlgHom K L ℂ) ≫ towerArrow K M L =
      changeArrow (IsScalarTower.toAlgHom K M ℂ) := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (algebraMap L ℂ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap M L)) =
      Spec.map (CommRingCat.ofHom (algebraMap M ℂ))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact (IsScalarTower.algebraMap_apply M L ℂ x).symm
  change Additive.ofMul (changeArrow (IsScalarTower.toAlgHom K L ℂ) ≫ towerArrow K M L ≫ b.toMul) =
    Additive.ofMul (changeArrow (IsScalarTower.toAlgHom K M ℂ) ≫ b.toMul)
  rw [← Category.assoc,h]

theorem markedTowerBetti
    (φ : schemePoints B (Over.mk (fieldSpecMap K M)) →+ Point (W.baseChange M))
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (uni : ℂ →+ Point ((W.baseChange M).baseChange ℂ))
    (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ))
    (Λ : ℤ × ℤ →+ ℂ) {N : ℕ} [NeZero N]
    (β : killedBy N (schemePoints B (Over.mk (fieldSpecMap K M))) ≃+ ZMod N × ZMod N)
    (ψM : Point ((W.baseChange M).baseChange ℂ) ≃+ schemePoints B (Over.mk (fieldSpecMap K ℂ)))
    (ψL : Point ((W.baseChange L).baseChange ℂ) ≃+ schemePoints B (Over.mk (fieldSpecMap K ℂ)))
    (compatM : ∀ x, ψM (complexPointEmbedding W M (φ x)) =
      restrictPoints B (changeArrow (IsScalarTower.toAlgHom K M ℂ)) x)
    (compatL : ∀ x, ψL (complexPointEmbedding W L (identify x)) =
      restrictPoints B (changeArrow (IsScalarTower.toAlgHom K L ℂ)) x)
    (proj : ∀ z, ψM (uni z) = ψL (exp z))
    (hβ : ∀ v : ℤ × ℤ, complexPointEmbedding W M (φ (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) =
      uni (Λ v / (N : ℂ))) :
    ∀ v : ℤ × ℤ, complexPointEmbedding W L
      (identify (towerPoints K M L B (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val)) =
        exp (Λ v / (N : ℂ)) := by
  intro v
  apply ψL.injective
  rw [compatL,markedTowerChange B,← compatM,hβ,proj]

#print axioms markedTowerBetti
end Q484.HeightFull
