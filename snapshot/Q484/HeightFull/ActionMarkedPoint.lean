import Q484.Height.SchemeFibre
import Q484.Geometry.Abelian
import Q484.Division.Torsion
import Q484.HeightFull.TowerDivision
import Q484.Geometry.FieldTopology
import Q484.Height.WeierstrassAction

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open WeierstrassCurve.Affine
set_option maxHeartbeats 1800000

theorem actionMarkedPoint {I K L : Type} [Fintype I] [Field K] [DecidableEq K]
    [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ] [Algebra K ℂ] [IsScalarTower K L ℂ]
    (W : WeierstrassCurve.Affine K)
    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] (A : AbelianVariety K)
    (arrow : G ⟶ (∏ᶜ fun _ : I => A.variety))
    [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => A.variety) k)]
    (identify : schemePoints A.variety (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (P : I → W.Point)
    (proj : ((fun k => identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => A.variety) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint W L (P j))
    (ψ : Point ((W.baseChange L).baseChange ℂ) ≃+ A.pointsOver ℂ)
    (base : ∀ a, ψ (complexPointEmbedding W L (identify a)) =
      restrictPoints A.variety (fieldTowerArrow K L ℂ) a) :
    ∀ i, ∃ x : schemePoints A.variety (Over.mk (𝟙 (Spec (.of K)))),
      restrictPoints A.variety (fieldPointArrow K ℂ) x =
        ψ (complexPointEmbedding W L (weierstrassBasePoint W L (P i))) := by
  intro i
  let π := arrow ≫ Pi.π (fun _ : I => A.variety) i
  refine ⟨Additive.ofMul (R.toMul ≫ π),?_⟩
  have h : identify (mapFieldPoints π (restrictPoints G (fieldPointArrow K L) R)) =
      weierstrassBasePoint W L (P i) := congrFun proj i
  rw [← h,base]
  apply Additive.toMul.injective
  change fieldPointArrow K ℂ ≫ R.toMul ≫ π =
    fieldTowerArrow K L ℂ ≫ (fieldPointArrow K L ≫ R.toMul) ≫ π
  rw [Category.assoc (fieldPointArrow K L),← Category.assoc (fieldTowerArrow K L ℂ),
    fieldTowerArrow_comp]

#print axioms actionMarkedPoint
end Q484.Height
