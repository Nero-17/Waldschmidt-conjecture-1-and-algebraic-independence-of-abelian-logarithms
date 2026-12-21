import Q484.Tensor.Lattice
import Q484.Unnumbered.AppALatticeJoinN6

namespace Q484.Tensor
open Q484.Stopping Q484.MovingCompare

theorem ju27IndexActual {N : ℕ}
    (W : Submodule ℚ (Fin 3 × Fin 3 → ℚ))
    (T : AddSubgroup (lattice W))
    (S : AddSubgroup (Fin 3 × Fin 3 → ZMod N))
    (g : (Fin 3 × Fin 3 → ZMod N) ≃+ (Fin 3 × Fin 3 → ZMod N))
    (hi : (S.map g.toAddMonoidHom ⊔
      (lattice W).toAddSubgroup.map (reduceIntegral N)).index = 1)
    (ht : 0 < T.index) :
    (S.map g.toAddMonoidHom ⊔
      T.map ((reduceIntegral N).comp (lattice W).toAddSubgroup.subtype)).index ≤
        T.index := by
  refine sublatticeIndexOneBound _ T _ ?_ ht
  have hr : ((reduceIntegral N).comp (lattice W).toAddSubgroup.subtype).range =
      (lattice W).toAddSubgroup.map (reduceIntegral N) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  rw [hr]
  exact hi

#print axioms ju27IndexActual
end Q484.Tensor
