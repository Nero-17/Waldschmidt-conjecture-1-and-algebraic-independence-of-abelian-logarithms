import Q484.SingleCrystal.WindowBettiPoint
import Q484.SingleCrystal.ChainPivotDescend
import Q484.Division.Descent
open CategoryTheory AlgebraicGeometry Q484.Readout
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry Q484.Division Q484.AddChange Q484.Projection.ProjectiveChart WeierstrassCurve.Affine
open scoped Classical CategoryTheory.MonObj
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] sectionAlgebra weierstrassAction
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] [DecidableEq Ω]
theorem manyPairAffineDescend (M : ManyNodeVectorModel K) (W : WeierstrassCurve.Affine K)
    (b : M.A.pointsOver Ω ≃+ Point (W.baseChange Ω))
    (hb : ∀ (g : Ω ≃ₐ[K] Ω) z, b (g • z) = g • b z)
    (compat : ∀ z x y h, b z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum Ω) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (F : IntermediateField K Ω) [Normal K F] [DecidableEq F] :
    ∃ φ : M.A.pointsOver F →+ Point (W.baseChange F), Function.Injective φ ∧
      (∀ y, Point.map (W' := W) (IsScalarTower.toAlgHom K F Ω) (φ y) =
        b (towerPoints K F Ω M.A.variety y)) ∧
      (∀ (g : F ≃ₐ[K] F) y, φ (g • y) = Point.map (W' := W) g.toAlgHom (φ y)) ∧
      (∀ z x y h, φ z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1]) ∧
      Function.Surjective φ := by
  obtain ⟨φ,inj,cast,eqv⟩ := windowBettiPoint (M:=F) W M.A.variety b hb
  refine ⟨φ,inj,cast,eqv,chainPivotDescend M W b φ cast compat,?_⟩
  intro p
  let j := Point.map (W' := W) (IsScalarTower.toAlgHom K F Ω)
  let a := b.symm (j p)
  have fixed : ∀ g ∈ F.fixingSubgroup, g • a = a := by
    intro g hg
    apply b.injective
    rw [hb,show b a = j p from b.apply_symm_apply _]
    change Point.map (W' := W) g.toAlgHom (j p) = j p
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg
    cases p with
    | zero => rfl
    | some x y h =>
      unfold j
      simp only [Point.map_some]
      congr 1
      · exact hg x x.property
      · exact hg y y.property
  have desc := descendFixed M.A.variety F.fixingSubgroup a fixed
  rw [InfiniteGalois.fixedField_fixingSubgroup] at desc
  obtain ⟨y,hy⟩ := desc
  refine ⟨y,Point.map_injective (W' := W) (IsScalarTower.toAlgHom K F Ω) ?_⟩
  rw [cast,hy]
  exact b.apply_symm_apply _
#print axioms manyPairAffineDescend
end Q484.JointCrystal

