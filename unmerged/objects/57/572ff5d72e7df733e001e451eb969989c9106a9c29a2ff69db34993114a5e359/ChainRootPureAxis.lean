import Q484.SingleCrystal.ChainNodeArchGridsEmbed
import Q484.SingleCrystal.ChainRootAxis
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
set_option quotPrecheck false
variable (ρ : M.A.pointsOver ℂ ≃+ Point (((markedShort g₂ g₃).baseChange F).baseChange ℂ))
    (hcast : ∀ y, ρ (restrictPoints M.A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) y) =
      complexPointEmbedding (markedShort g₂ g₃) F (φ y))
include D inj compat deg hcast in
theorem chainRootPureAxis {N : ℕ} [NeZero N]
    (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (x : killedBy N (M.A.pointsOver F)) (hx : x.val ≠ 0) :
    N • (vectorLocalAtZero M.E M.e M.s (ρ.symm (complexPointEmbedding (markedShort g₂ g₃) F (φ x.val))) +
      vectorPairMap M.E (algebraMap K ℂ) (fun _ => M.c) (algebraMap F ℂ (M.value (M.pure β x.val)))) = 0 := by
  let Y := (markedVectorBasis M.E M.e F β).symm (β x)
  have pr : M.E.project _ Y.val = x.val := by
    apply congrArg Subtype.val (α := killedBy N (M.A.pointsOver F))
      (a₁ := torsionProjection N (M.E.project _) Y)
    apply β.injective
    exact (markedVectorBasis M.E M.e F β).apply_symm_apply (β x)
  rw [M.pure_eq β _ Y.val pr Y.property,M.chainRootAxis D g₃ φ inj compat deg ρ hcast Y.val _ pr hx,
    ← map_nsmul,Y.property,map_zero]
#print axioms chainRootPureAxis
end
end Q484.JointCrystal.ManyNodeVectorModel

