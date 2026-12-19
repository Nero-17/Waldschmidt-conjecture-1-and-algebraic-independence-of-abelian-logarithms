import Q484.HeightFull.RankPencilBasis
import Q484.HeightFull.BernardiGrid

namespace Q484.Height
open scoped TensorProduct
variable {I G : Type} [Fintype I] [LinearOrder I] [AddCommGroup G]

def RankRegulatorStatement (K L : Type) [Field K] [Field L] [Algebra K L]
    {F : Type} [Field F] [Algebra F L]
    (P : I → G) (q : G →+ F) (h : G → F) : Prop :=
    ∃ e : Module.Basis I F (TensorProduct ℤ F G),
    ∃ B : LinearMap.BilinForm F (TensorProduct ℤ F G),
    ∃ f : TensorProduct ℤ F G →ₗ[F] F,
    (∀ i, e i = (1 : F) ⊗ₜ[ℤ] P i) ∧
    (∀ x y, B ((1 : F) ⊗ₜ[ℤ] x) ((1 : F) ⊗ₜ[ℤ] y) = heightPolar h x y) ∧
    (∀ x, f ((1 : F) ⊗ₜ[ℤ] x) = q x) ∧
    let M := LinearMap.BilinForm.toMatrix e B
    let v := fun i => f (e i)
    let r := fun i : Bool => if i then -dotProduct v (M.adjugate.mulVec v) else M.det
    (∀ s : Bool → F, (∀ c : F, s false - c * s true =
      (M + c • Matrix.vecMulVec v v).det) ↔ s = r) ∧
    AlgebraicIndependent K (fun i => algebraMap F L (r i)) ∧
    Transcendental K (algebraMap F L (r false / r true)) ∧
    ∀ c : F, ¬ (B + c • f.smulRight f).Nondegenerate ↔ c = r false / r true

end Q484.Height
