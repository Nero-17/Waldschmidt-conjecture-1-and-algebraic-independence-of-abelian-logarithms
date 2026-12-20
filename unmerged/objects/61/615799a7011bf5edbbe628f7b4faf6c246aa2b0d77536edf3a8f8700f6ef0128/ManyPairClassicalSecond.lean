import Q484.SingleCrystal.ChainRootPureAxis
import Q484.HeightFull.GridVectorDivision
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
theorem manyPairClassicalSecond {N : ℕ} [NeZero N]
    (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (x : killedBy N (M.A.pointsOver F)) (hx : x.val ≠ 0)
    (v : ℤ × ℤ) (z t : ℂ) (hz : z = D.Λ v / N) (ht : t = D.quasi v / N)
    (hu : ρ (D.projC z) = complexPointEmbedding (markedShort g₂ g₃) F (φ x.val)) :
    algebraMap F ℂ (M.value (M.pure β x.val)) = t - D.ζ z := by
  have h := M.chainRootPureAxis D g₃ φ inj compat deg ρ hcast β x hx
  have h₀ : D.projC z ≠ 0 := by
    intro he
    rw [he,map_zero] at hu
    exact hx (inj ((complexPointEmbedding_injective (markedShort g₂ g₃) F)
      (hu.symm.trans (by rw [map_zero,map_zero]))))
  rw [← hu,AddEquiv.symm_apply_apply,← D.ch _ _ h₀] at h
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine gridVectorDivision D.expV D.vertical (N:=N) (k:=0) (q:=0) (r:=0) (z:=z) (t:=t)
    (D.periodV v) ?_ ?_ _ ?_ _ D.ζ rfl
  · rw [hz,Nat.cast_zero,zero_mul,zero_add,mul_div_cancel₀ _ hn]
  · rw [ht,Nat.cast_zero,zero_mul,zero_add,mul_div_cancel₀ _ hn]
  · rw [zero_smul]
    exact h

#print axioms manyPairClassicalSecond
end
end Q484.JointCrystal.ManyNodeVectorModel
