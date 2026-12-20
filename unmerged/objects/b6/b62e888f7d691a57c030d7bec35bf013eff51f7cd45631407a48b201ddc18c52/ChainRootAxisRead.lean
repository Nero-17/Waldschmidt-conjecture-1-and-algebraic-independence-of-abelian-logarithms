import Q484.SingleCrystal.ChainNodeArchGridsEmbed
import Q484.SingleCrystal.ChainRootMarkedAxis
import Q484.SingleCrystal.ChainRootPureAxis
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
theorem chainRootAxisRead {N : ℕ} [NeZero N] {I : Type}
    (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (R : I → M.E.points) (z t : I → ℂ)
    (hR : ∀ i, restrictPoints M.E.total (fieldPointArrow K ℂ) (R i) = D.expV (z i,t i)) :
    let read := fun x v => vectorLocalAtZero M.E M.e M.s (ρ.symm x) +
      vectorPairMap M.E (algebraMap K ℂ) (fun _ => M.c) (algebraMap F ℂ v)
    (∀ i (y : M.E.ambientPoints F) (m : ℕ), M.E.project _ y ≠ 0 →
      N • y = m • restrictPoints M.E.total (fieldPointArrow K F) (R i) →
      N • read (complexPointEmbedding (markedShort g₂ g₃) F (φ (M.E.project _ y))) (M.value y) =
        m • D.expV (z i,t i)) ∧
    (∀ y : killedBy N (M.A.pointsOver F), y.val ≠ 0 →
      N • read (complexPointEmbedding (markedShort g₂ g₃) F (φ y.val)) (M.value (M.pure β y.val)) = 0) := by
  intro read
  exact ⟨fun i => M.chainRootMarkedAxis D g₃ φ inj compat deg ρ hcast (N:=N)
    (R i) (z i,t i) (hR i), M.chainRootPureAxis D g₃ φ inj compat deg ρ hcast β⟩
#print axioms chainRootAxisRead
end
end Q484.JointCrystal.ManyNodeVectorModel

