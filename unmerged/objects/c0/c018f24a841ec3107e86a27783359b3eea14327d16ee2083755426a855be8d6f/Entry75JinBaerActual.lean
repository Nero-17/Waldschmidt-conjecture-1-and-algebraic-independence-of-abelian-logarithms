import Q484.JointCrystal.CurveBaerEvaluation
import Q484.JointCrystal.CurveRigidPull
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height
attribute [local instance] curve_multiply_hom
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {L : Type} [Field L] {T H H₀ : Over (Spec (.of L))}
  [GrpObj T] [GrpObj H] [GrpObj H₀] [IsCommMonObj H₀]

theorem entry75JinBaerDelta (A : AbelianVariety L) (N : ℕ)
    (q₀ : H₀ ⟶ A.variety) [IsMonHom q₀]
    (w : H ⟶ H₀) (q : H ⟶ A.variety) [IsMonHom w] [IsMonHom q]
    (pull : IsPullback w q q₀ (A.multiplication (N : ℤ)))
    (b₀ : T ⟶ H₀) [Mono b₀] [IsMonHom b₀]
    (ker : ∀ U (z : U ⟶ H₀), z ≫ q₀ = 1 → ∃ t, t ≫ b₀ = z)
    (sectionMap : A.variety ⟶ H₀) [IsMonHom sectionMap]
    (hs : sectionMap ≫ q₀ = A.multiplication (N : ℤ)) :
    ∃ δ : H ⟶ T, IsMonHom δ ∧ δ ≫ b₀ = w / (q ≫ sectionMap) ∧
      ∀ b : T ⟶ H, b ≫ w = b₀ → b ≫ q = 1 → b ≫ δ = 𝟙 T := by
  obtain ⟨δ,hd⟩ := ker H (w / (q ≫ sectionMap)) (by
    rw [GrpObj.div_comp,Category.assoc,hs,pull.w,div_eq_mul_inv,mul_inv_cancel])
  refine ⟨δ,?_,hd,?_⟩
  · apply isMonHom_of_additive
    intro U x y
    change (x.toMul * y.toMul) ≫ δ = (x.toMul ≫ δ) * (y.toMul ≫ δ)
    apply (cancel_mono b₀).mp
    rw [Category.assoc,hd,MonObj.mul_comp,Category.assoc,Category.assoc,hd,
      GrpObj.comp_div,GrpObj.comp_div,GrpObj.comp_div,MonObj.mul_comp,MonObj.mul_comp]
    exact mul_div_mul_comm _ _ _ _
  · intro b hw hq
    apply (cancel_mono b₀).mp
    rw [Category.assoc,hd,GrpObj.comp_div,hw,← Category.assoc,hq,MonObj.one_comp,
      div_one,Category.id_comp]

#print axioms entry75JinBaerDelta

end Q484.JointCrystal
