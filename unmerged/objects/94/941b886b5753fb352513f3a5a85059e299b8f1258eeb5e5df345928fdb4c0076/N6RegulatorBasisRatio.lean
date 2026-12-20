import Q484.HeightFull.RankRegulatorStatement
namespace Q484.Height
open scoped TensorProduct
variable {I G F : Type} [AddCommGroup G] [Field F]

theorem n6RegulatorBasisRatio
    (P : I → G) (e : Module.Basis I F (TensorProduct ℤ F G))
    (he : ∀ i, e i = (1 : F) ⊗ₜ[ℤ] P i)
    (q : G →+ F) (h : G → F)
    (B B' : LinearMap.BilinForm F (TensorProduct ℤ F G))
    (f f' : TensorProduct ℤ F G →ₗ[F] F)
    (hb : ∀ x y, B ((1 : F) ⊗ₜ[ℤ] x) ((1 : F) ⊗ₜ[ℤ] y) = heightPolar h x y)
    (hb' : ∀ x y, B' ((1 : F) ⊗ₜ[ℤ] x) ((1 : F) ⊗ₜ[ℤ] y) = heightPolar h x y)
    (hf : ∀ x, f ((1 : F) ⊗ₜ[ℤ] x) = q x)
    (hf' : ∀ x, f' ((1 : F) ⊗ₜ[ℤ] x) = q x)
    (r s : Bool → F)
    (hr : ∀ c : F, ¬ (B + c • f.smulRight f).Nondegenerate ↔ c = r false / r true)
    (hs : ∀ c : F, ¬ (B' + c • f'.smulRight f').Nondegenerate ↔ c = s false / s true) :
    r false / r true = s false / s true := by
  have beq : B = B' := by
    apply e.ext
    intro i
    apply e.ext
    intro j
    rw [he i, he j, hb, hb']
  have feq : f = f' := by
    apply e.ext
    intro i
    rw [he i, hf, hf']
  subst B'
  subst f'
  exact (hs _).mp ((hr _).mpr rfl)
#print axioms n6RegulatorBasisRatio
end Q484.Height
