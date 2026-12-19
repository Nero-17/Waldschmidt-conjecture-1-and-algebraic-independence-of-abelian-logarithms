import Q484.Crystal.LocalRoot23

namespace Q484.Crystal.NeroFirstCopy

theorem localScaleTower23 {F L K : Type*} [Field F] [Field L] [Algebra F L]
    [NormedField K] (σ : F →+* K) (τ : L →+* K)
    (hext : τ.comp (algebraMap F L) = σ) (w : F) (a : L) (π : K)
    (hπ : π ^ 2 = σ ((-w - 1) / 2) - 1)
    (ha : a ^ 2 = algebraMap F L ((-w - 1) / 2) - 1) :
    π ∈ fixedUniqueClosure τ := by
  apply localRoot23 τ a π
  rw [ha, map_sub, map_one]
  have h : τ (algebraMap F L ((-w - 1) / 2)) = σ ((-w - 1) / 2) :=
    DFunLike.congr_fun hext _
  rw [h]
  exact hπ

#print axioms localScaleTower23

end Q484.Crystal.NeroFirstCopy
