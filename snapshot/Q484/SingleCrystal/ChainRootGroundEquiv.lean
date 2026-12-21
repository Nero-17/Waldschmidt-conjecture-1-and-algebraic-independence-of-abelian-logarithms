import Q484.SingleCrystal.ChainRootBettiGround
import Q484.SingleCrystal.ChainPivotGround
import Q484.Curve.ModelFixedPoints
open CategoryTheory AlgebraicGeometry Q484.Readout
namespace Q484.JointCrystal
open Q484.Geometry Q484.AddChange Q484.Projection.ProjectiveChart WeierstrassCurve.Affine Q484.Height
open scoped Classical CategoryTheory.MonObj
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] sectionAlgebra
theorem chainRootGroundEquiv {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
    [IsGalois K D] [IsAlgClosed D] [DecidableEq D]
    (M : ManyNodeVectorModel K) (W : WeierstrassCurve.Affine K)
    (b : M.A.pointsOver D ≃+ Point (W.baseChange D))
    (hb : letI := weierstrassAction W D
          ∀ (g : D ≃ₐ[K] D) y, b (g • y) = g • b y)
    (comp : ∀ z x y h, b z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum D) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1]) :
    ∃ φK : M.A.points →+ W.Point, Function.Injective φK ∧ Function.Surjective φK ∧
      (∀ y, b (restrictPoints M.A.variety (fieldPointArrow K D) y) =
        abscissaPoint W (algebraMap K D) (φK y)) ∧
      ∀ z x y h, φK z = .some x y h →
        ∃ hy : (markedSelfEquiv M.A.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ M.e ⁻¹ᵁ U K 2,
          pivotRatios M.e 2 (markedSelfEquiv M.A.variety z) hy = ![x,y,1] := by
  obtain ⟨φK,inj,eq⟩ := chainRootBettiGround W M.A.variety b hb
  refine ⟨φK,inj,?_,eq,chainPivotGround M W b φK eq comp⟩
  intro x
  let z := abscissaPoint W (algebraMap K D) x
  have fix (g : D ≃ₐ[K] D) : g • b.symm z = b.symm z := by
    apply b.injective
    rw [hb,b.apply_symm_apply]
    change Point.map (W' := W) g.toAlgHom z = z
    unfold z
    cases x with
    | zero => rfl
    | some x y h =>
      change Point.some (g (algebraMap K D x)) (g (algebraMap K D y)) _ = Point.some _ _ _
      congr 1 <;> exact g.commutes _
  obtain ⟨y,hy⟩ := Q484.Curve.fieldPointFixed M.A (b.symm z) fix
  refine ⟨y,abscissaPoint_injective W (algebraMap K D) ?_⟩
  rw [← eq]
  exact (congrArg b hy).trans (b.apply_symm_apply z)
#print axioms chainRootGroundEquiv
end Q484.JointCrystal
