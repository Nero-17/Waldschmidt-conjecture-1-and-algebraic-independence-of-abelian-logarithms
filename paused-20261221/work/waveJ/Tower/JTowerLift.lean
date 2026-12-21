import Q484.SignedFull.SingleTowerLift43

namespace Q484.CompareFull.Split

theorem towerLiftGoodRowsIff {J G F K : Type} [Field F] [Field K]
    (σ : F →+* K) (except : Finset G)
    (A B : Matrix (J × G) (J × G) F) :
    (∀ i j, i.2 ∉ except → A.map σ i j = B.map σ i j) ↔
      (∀ i j, i.2 ∉ except → A i j = B i j) := by
  constructor
  · intro h i j hi
    exact σ.injective (h i j hi)
  · intro h i j hi
    exact congrArg σ (h i j hi)

theorem towerLiftGoodRowsOfZeroDifference {J G F K : Type} [Field F] [Field K]
    (σ : F →+* K) (except : Finset G)
    (A B : Matrix (J × G) (J × G) F)
    (Dstar : Matrix (J × G) (J × G) K) (hB : B.map σ = Dstar)
    (hs : ∀ i j, (A - B) i j ≠ 0 → i.2 ∈ except) :
    ∀ i j, i.2 ∉ except → A.map σ i j = Dstar i j := by
  rw [← hB]
  apply (towerLiftGoodRowsIff σ except A B).2
  intro i j hi
  apply sub_eq_zero.mp
  exact Classical.byContradiction fun h => hi (hs i j h)

end Q484.CompareFull.Split
