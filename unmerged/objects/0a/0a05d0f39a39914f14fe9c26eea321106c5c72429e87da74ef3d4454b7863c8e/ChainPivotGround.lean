import Q484.SingleCrystal.ChainPivotDescend
import Q484.HeightComplex.MarkedSelfEquiv
import Q484.HeightFull.AbscissaPoint
open CategoryTheory AlgebraicGeometry Q484.Readout
namespace Q484.JointCrystal
open Q484.Geometry Q484.AddChange Q484.Projection.ProjectiveChart WeierstrassCurve.Affine Q484.Height
open scoped Classical CategoryTheory.MonObj
set_option maxHeartbeats 2200000
attribute [local instance] sectionAlgebra

theorem chainPivotGround {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
    [DecidableEq K] [DecidableEq D]
    (M : ManyNodeVectorModel K) (W : WeierstrassCurve.Affine K)
    (b : M.A.pointsOver D ≃+ Point (W.baseChange D))
    (φK : M.A.points →+ W.Point)
    (eq : ∀ y, b (restrictPoints M.A.variety (fieldPointArrow K D) y) =
      abscissaPoint W (algebraMap K D) (φK y))
    (compat : ∀ z x y h, b z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum D) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1]) :
    ∀ z x y h, φK z = .some x y h →
      ∃ hy : (markedSelfEquiv M.A.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ M.e ⁻¹ᵁ U K 2,
        pivotRatios M.e 2 (markedSelfEquiv M.A.variety z) hy = ![x,y,1] := by
  intro z x y h hx
  let σ := IsScalarTower.toAlgHom K K D
  let v := markedSelfEquiv M.A.variety z
  let w := restrictPoints M.A.variety (changeArrow σ) v
  have ev : restrictPoints M.A.variety (fieldPointArrow K D) z = w := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change fieldSpecMap K D ≫ z.toMul.left = fieldSpecMap K D ≫ fieldSpecMap K K ≫ z.toMul.left
    rw [markedSelfMap,Category.id_comp]
  have he := eq z
  rw [ev,hx] at he
  obtain ⟨hd,hr⟩ := compat w (σ x) (σ y) _ he
  have hf := (change_mem σ (M.e ⁻¹ᵁ U K 2) v.toMul).mp hd
  refine ⟨hf,?_⟩
  funext j
  apply σ.injective
  change σ (pivotRatios M.e 2 v hf j) = σ (![x,y,1] j)
  have hv : σ (pivotRatios M.e 2 v hf j) = pivotRatios M.e 2 w hd j :=
    change_eval σ _ v.toMul hf hd _
  rw [hv,hr]
  fin_cases j <;> simp

#print axioms chainPivotGround
end Q484.JointCrystal
