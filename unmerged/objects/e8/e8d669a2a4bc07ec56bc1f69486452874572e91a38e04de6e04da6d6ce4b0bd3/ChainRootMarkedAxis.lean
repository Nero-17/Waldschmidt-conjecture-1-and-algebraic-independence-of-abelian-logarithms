import Q484.SingleCrystal.ChainRootAxis
import Q484.HeightFull.MarkedArchChange
namespace Q484.JointCrystal.ManyNodeVectorModel
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
set_option Elab.async false
variable {K F : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field F] [NumberField F]
    [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ]
    (M : ManyNodeVectorModel K) {g₂ : K} (D : MarkedArchClassical M.E M.e M.s M.c g₂)
    (g₃ : K) (φ : M.A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (deg : M.E.degree = 1)
set_option quotPrecheck false
variable (ρ : M.A.pointsOver ℂ ≃+ Point (((markedShort g₂ g₃).baseChange F).baseChange ℂ))
    (hcast : ∀ y, ρ (restrictPoints M.A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) y) =
      complexPointEmbedding (markedShort g₂ g₃) F (φ y))
include inj compat deg hcast in
theorem chainRootMarkedAxis {N : ℕ} (R : M.E.points) (u : ℂ × ℂ)
    (hR : restrictPoints M.E.total (fieldPointArrow K ℂ) R = D.expV u)
    (y : M.E.ambientPoints F) (m : ℕ) (hy : M.E.project _ y ≠ 0)
    (div : N • y = m • restrictPoints M.E.total (fieldPointArrow K F) R) :
    N • (vectorLocalAtZero M.E M.e M.s (ρ.symm (complexPointEmbedding (markedShort g₂ g₃) F (φ (M.E.project _ y)))) +
      vectorPairMap M.E (algebraMap K ℂ) (fun _ => M.c) (algebraMap F ℂ (M.value y))) =
      m • D.expV u := by
  apply M.chainRootAxis_mul D g₃ φ inj compat deg ρ hcast y _ rfl hy N m u
  rw [div,map_nsmul,markedArchIncl M.E.total (IsScalarTower.toAlgHom K F ℂ) R,hR]

#print axioms chainRootMarkedAxis
end
end Q484.JointCrystal.ManyNodeVectorModel

