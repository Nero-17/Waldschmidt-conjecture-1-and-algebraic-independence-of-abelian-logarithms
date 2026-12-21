import Q484.Crystal.LocalMapFrame23
import Q484.Crystal.LocalSolve23

namespace Q484.Crystal

theorem localQuotient23 {K V W H : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]
    (S : Subfield K) (b : Module.Basis (Fin 2) K V) (c : Module.Basis (Fin 2) K W)
    (q : V →ₗ[K] W) (x : H ≃ₗ[K] W) (y : H ≃ₗ[K] V) (p : Module.End K H) (z : H)
    (det : (LinearMap.toMatrix b c q).det ≠ 0)
    (small : ∀ i j, LinearMap.toMatrix b c q i j ∈ S)
    (comm : q (y z) = x (p z)) (source : ∀ i, c.repr (x (p z)) i ∈ S) :
    ∀ j, b.repr (y z) j ∈ S := by
  refine localSolve23 S (LinearMap.toMatrix b c q) (fun i => b.repr (y z) i) det small ?_
  intro i
  rw [localMapFrame23 q b c (y z), comm]
  exact source i

#print axioms localQuotient23
end Q484.Crystal
