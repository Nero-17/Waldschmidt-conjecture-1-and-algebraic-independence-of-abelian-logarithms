import Mathlib

namespace Q484.Crystal.NeroFirstCopy

theorem firstCMShiftActualEmbedN7 {O K H : Type} [CommRing O] [Field K]
    [AddCommGroup H] [Module K H] (f : O →+* K) (g : (K × K) ≃ₗ[K] H) :
    ∃ j : (O × O) →ₛₗ[f] H, j (1,0) = g (1,0) ∧ j (0,1) = g (0,1) ∧
      ∀ x : O × O, j x = g (f x.1,f x.2) := by
  let j : (O × O) →ₛₗ[f] H :=
    { toFun := fun x => g (f x.1,f x.2)
      map_add' := by
        intro x y
        rw [← g.map_add]
        congr 1
        ext <;> simp
      map_smul' := by
        intro a x
        rw [← g.map_smul]
        congr 1
        ext <;> simp [smul_eq_mul] }
  have coord (x : O × O) : j x = g (f x.1,f x.2) := rfl
  exact ⟨j,by simp [coord],by simp [coord],coord⟩

#print axioms firstCMShiftActualEmbedN7
end Q484.Crystal.NeroFirstCopy
