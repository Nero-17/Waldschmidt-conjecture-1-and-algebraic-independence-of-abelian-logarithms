import Q484.JointCrystal.ManyPairClassicalSecond
import Q484.JointCrystal.ManyPairSlopeDisc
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
open Q484.Crystal Q484.CrystalFull
include D inj compat deg hcast in
theorem manyPairSlopeClassical {N : ℕ} [NeZero N]
    (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (x : killedBy N (M.A.pointsOver F)) (hx : x.val ≠ 0)
    {k H : Type} [Field k] [DecidableEq k] [Field H] [DecidableEq H] [CharZero H]
    (W : WeierstrassCurve k) (E : WeierstrassCurve H)
    (e : killedBy N E.toAffine.Point ≃+ killedBy N W.toAffine.Point)
    (card : Nat.card {P : W.toAffine.Point // N • P = 0} = N^2)
    (j : H →+* ℂ) (hi : Function.Injective D.Λ)
    (z : W.toAffine.Point → ℂ)
    (add : ∀ P Q, N • P = 0 → N • Q = 0 → z P + z Q - z (P+Q) ∈ D.Λ.range)
    (mem : ∀ P, N • P = 0 → P ≠ 0 → D.S (z P) ≠ 0)
    (coords : ∀ P, N • P = 0 → P ≠ 0 →
      D.X (z P) = j (affineCoords E.toAffine (jetLabelPoint e P) false + E.b₂/12) ∧
      D.Y (z P) = j (2*affineCoords E.toAffine (jetLabelPoint e P) true +
        E.a₁*affineCoords E.toAffine (jetLabelPoint e P) false + E.a₃))
    (c : W.toAffine.Point → H) (hc : JetModelSlopeLaw W E e c)
    (T : W.toAffine.Point) (hT : N • T = 0) (nT : T ≠ 0)
    (v : ℤ × ℤ) (hv : z T = D.Λ v / N)
    (hu : ρ (D.projC (z T)) = complexPointEmbedding (markedShort g₂ g₃) F (φ x.val)) :
    j (c T) = algebraMap F ℂ (M.value (M.pure β x.val)) := by
  rw [M.manyPairClassicalSecond D g₃ φ inj compat deg ρ hcast β x hx v (z T) (D.quasi v / N) hv rfl hu]
  exact manyPairSlopeDisc W E e (NeZero.pos N) card j D.disc D.Λ D.quasi D.h hi z add mem coords c hc T hT nT v hv
#print axioms manyPairSlopeClassical
end
end Q484.JointCrystal.ManyNodeVectorModel
