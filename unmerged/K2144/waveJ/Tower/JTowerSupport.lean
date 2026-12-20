import Q484.SignedFull.SingleTowerLift43

namespace Q484.CompareFull.Split
open scoped Classical

theorem singleTowerExceptionalRowSupport {J G V F K : Type} [Fintype J] [Fintype G]
    [Field F] [Field K] (except : V → Finset G) (v : V) (σ : F →+* K)
    (A : Matrix (J × G) (J × G) F) (Dstar : Matrix (J × G) (J × G) K)
    (good : ∀ i j, i.2 ∉ except v → A.map σ i j = Dstar i j) :
    Function.support (fun i => (A.map σ - Dstar) i) ⊆
      ↑((Finset.univ : Finset J) ×ˢ except v) := by
  intro i hi
  change (A.map σ - Dstar) i ≠ 0 at hi
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  by_contra h
  apply hi
  funext j
  exact sub_eq_zero.mpr (good i j h)

#print axioms singleTowerExceptionalRowSupport
end Q484.CompareFull.Split
