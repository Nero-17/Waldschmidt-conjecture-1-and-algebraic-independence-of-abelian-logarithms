import Q484.HeightFull.RankCompatible
import Q484.Height.BernardiUniqueGlobal

open scoped TensorProduct
namespace Q484.Height

theorem rankHeightCompat {I G F : Type*} [AddCommGroup G] [Field F] [CharZero F]
    (e : Module.Basis I F (F ⊗[ℤ] G)) (P : I → G)
    (he : ∀ i, e i = 1 ⊗ₜ[ℤ] P i)
    (e₀ : Module.Basis I ℤ (G ⧸ Submodule.torsion ℤ G))
    (hp : ∀ i, (Submodule.torsion ℤ G).mkQ (P i) = e₀ i)
    {b h : G → F} (hh : BernardiNormalized b h) (q : G →+ F)
    (B : LinearMap.BilinForm F (F ⊗[ℤ] G)) (f : (F ⊗[ℤ] G) →ₗ[F] F)
    (hb : ∀ i j, B (e i) (e j) = heightPolar h (P i) (P j))
    (hf : ∀ i, f (e i) = q (P i)) :
    (∀ x y : G, B (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y) = heightPolar h x y) ∧
    ∀ x : G, f (1 ⊗ₜ[ℤ] x) = q x := by
  let ι : G →+ (F ⊗[ℤ] G) := {
    toFun := fun x => (1 : F) ⊗ₜ[ℤ] x
    map_zero' := by simp
    map_add' := by intros; rw [TensorProduct.tmul_add] }
  exact rankCompatible e P ι (fun i => (he i).symm) e₀ hp (heightPolar h) q
    hh.polar.2.1 hh.polar.2.2.1 (map_add q) B f hb hf

#print axioms rankHeightCompat
end Q484.Height

