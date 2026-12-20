import Q484.Spectral.InjectivePlacementN6
namespace Q484.Spectral
open Real Q484.Tensor
open scoped Classical
set_option maxHeartbeats 1000000
theorem n6OfOrdinary {T : ImageTarget} (ord : T.ordinary) : InjectivePlacementN6 T := by
  refine ⟨ord.nonneg,ord.self,ord.zero,ord.collapse,ord.transport,?_,?_,ord.wire⟩
  · intro S _ _ x _ pos
    obtain ⟨a,b,hab⟩ := pos
    obtain ⟨Q,t,ht,price,placed⟩ := ord.normal S x
    refine ⟨Q,t,lt_of_le_of_ne ht ?_,price⟩
    intro he
    let e : Fin 2 → S := ![a,b]
    let D := fun u : Fin 2 => u ∈ ({0,1} : Finset (Fin 2)) → ZMod 2
    let V : (∀ u, D u) → ℂ :=
      fullDiagonal (({0,1} : Finset (Fin 2)) : Set (Fin 2)) (ZMod 2)
    have hz : T.cost (Fin 2) (x ∘ e) D V = 0 := by
      by_cases h : V = 0
      · rw [h,ord.zero]
      rw [placed _ e D V h, ← he, zero_mul]
    have hw : T.cost (Fin 2) (x ∘ e) D V = T.dist (x a) (x b) :=
      ord.wire (x ∘ e) 0 1 (by decide)
    exact (ne_of_gt hab) (hw.symm.trans hz)
  · intro S _ _ x I _ e D _ V hV
    obtain ⟨Q,t,_,price,placed⟩ := ord.normal S x
    have hg : incidenceTensor e D V ≠ 0 := by
      intro he
      apply hV
      funext v
      exact congrFun he (incidenceEquiv e D v)
    exact (placed I e D V hV).trans (price _ _ hg).symm

#print axioms n6OfOrdinary
end Q484.Spectral
