import Q484.Crystal.LocalRoot23

namespace Q484.Crystal.NeroFirstCopy

theorem localScale23 {F K : Type*} [Field F] [NormedField K]
    (σ : F →+* K) (w a : F) (π : K)
    (hπ : π ^ 2 = σ ((-w - 1) / 2) - 1)
    (ha : a ^ 2 = (-w - 1) / 2 - 1) : π ∈ fixedUniqueClosure σ := by
  apply localRoot23 σ a π
  rw [ha, map_sub, map_one]
  exact hπ

#print axioms localScale23

end Q484.Crystal.NeroFirstCopy
