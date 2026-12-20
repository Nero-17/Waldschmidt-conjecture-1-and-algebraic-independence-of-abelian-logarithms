import Q484.SingleCrystal.ChainBettiAt
open CategoryTheory AlgebraicGeometry Q484.Readout
namespace Q484.JointCrystal
open Q484.Geometry Q484.AddChange Q484.Projection.ProjectiveChart WeierstrassCurve.Affine
open scoped Classical CategoryTheory.MonObj
set_option maxHeartbeats 2200000
attribute [local instance] sectionAlgebra

theorem chainPivotDescend {K F D : Type} [Field K] [NumberField K] [Field F] [Field D]
    [Algebra K F] [Algebra K D] [Algebra F D] [IsScalarTower K F D]
    [DecidableEq F] [DecidableEq D]
    (M : ManyNodeVectorModel K) (W : WeierstrassCurve.Affine K)
    (b : M.A.pointsOver D ≃+ Point (W.baseChange D))
    (φ : M.A.pointsOver F →+ Point (W.baseChange F))
    (lift : ∀ z, Point.map (W' := W) (IsScalarTower.toAlgHom K F D) (φ z) =
      b (towerPoints K F D M.A.variety z))
    (compat : ∀ z x y h, b z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum D) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1]) :
    ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1] := by
  intro z x y h hx
  let σ := IsScalarTower.toAlgHom K F D
  have he := (lift z).symm
  rw [hx,Point.map_some] at he
  obtain ⟨hd,hr⟩ := compat _ _ _ _ he
  have hf := (change_mem σ (M.e ⁻¹ᵁ U K 2) z.toMul).mp hd
  refine ⟨hf,?_⟩
  funext j
  apply σ.injective
  have hv : σ (pivotRatios M.e 2 z hf j) =
      pivotRatios M.e 2 (towerPoints K F D M.A.variety z) hd j :=
    change_eval σ _ z.toMul hf hd _
  change σ (pivotRatios M.e 2 z hf j) = σ (![x,y,1] j)
  rw [hv,hr]
  fin_cases j <;> simp [σ]

#print axioms chainPivotDescend
end Q484.JointCrystal
