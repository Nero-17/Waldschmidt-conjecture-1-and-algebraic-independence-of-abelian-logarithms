import Q484.SingleCrystal.ChainNodeArchGridsEmbed
import Q484.SingleCrystal.ChainVectorSection
import Q484.HeightFull.GridAffineValue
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
variable (ρ : M.A.pointsOver ℂ ≃+ Point (((markedShort g₂ g₃).baseChange F).baseChange ℂ))
    (hcast : ∀ y, ρ (restrictPoints M.A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) y) =
      complexPointEmbedding (markedShort g₂ g₃) F (φ y))
include D inj compat deg hcast in
theorem chainRootAxis (Y : M.E.ambientPoints F) (x : M.A.pointsOver F)
    (pr : M.E.project _ Y = x) (hx : x ≠ 0) :
    vectorLocalAtZero M.E M.e M.s (ρ.symm (complexPointEmbedding (markedShort g₂ g₃) F (φ x))) +
      vectorPairMap M.E (algebraMap K ℂ) (fun _ => M.c) (algebraMap F ℂ (M.value Y)) =
      restrictPoints M.E.total (changeArrow (IsScalarTower.toAlgHom K F ℂ)) Y := by
  have hh : ρ.symm (complexPointEmbedding (markedShort g₂ g₃) F (φ x)) = restrictPoints M.A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) x :=
    ρ.symm_apply_eq.mpr (hcast x).symm
  rw [hh,← pr]
  exact (M.archEmbed D g₃ φ inj compat deg (IsScalarTower.toAlgHom K F ℂ)).readV Y (pr.trans_ne hx)

include inj compat deg hcast in
theorem chainRootAxis_mul (Y : M.E.ambientPoints F) (x : M.A.pointsOver F)
    (pr : M.E.project _ Y = x) (hx : x ≠ 0) (N r : ℕ) (u : ℂ × ℂ)
    (div : restrictPoints M.E.total (changeArrow (IsScalarTower.toAlgHom K F ℂ)) (N • Y) = r • D.expV u) :
    N • (vectorLocalAtZero M.E M.e M.s (ρ.symm (complexPointEmbedding (markedShort g₂ g₃) F (φ x))) +
      vectorPairMap M.E (algebraMap K ℂ) (fun _ => M.c) (algebraMap F ℂ (M.value Y))) =
      r • D.expV u := by
  rw [M.chainRootAxis D g₃ φ inj compat deg ρ hcast Y x pr hx,← map_nsmul]
  exact div
#print axioms chainRootAxis
#print axioms chainRootAxis_mul
end
end Q484.JointCrystal.ManyNodeVectorModel
