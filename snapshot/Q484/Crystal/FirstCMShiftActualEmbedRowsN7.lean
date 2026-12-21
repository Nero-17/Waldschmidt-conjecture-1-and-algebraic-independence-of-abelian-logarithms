import Q484.Crystal.FirstCMShiftActualEmbedN7

namespace Q484.Crystal.NeroFirstCopy

theorem firstCMShiftActualEmbedRowsN7 {O K H : Type} [CommRing O] [Field K]
    [AddCommGroup H] [Module K H] (f : O →+* K) (g : (K × K) ≃ₗ[K] H)
    (T : Module.End O (O × O)) (U : Module.End K H)
    (e₀ : g (f (T (1,0)).1,f (T (1,0)).2) = U (g (1,0)))
    (e₁ : g (f (T (0,1)).1,f (T (0,1)).2) = U (g (0,1))) :
    ∃ j : (O × O) →ₛₗ[f] H, j (1,0) = g (1,0) ∧ j (0,1) = g (0,1) ∧
      j (T (1,0)) = U (j (1,0)) ∧ j (T (0,1)) = U (j (0,1)) := by
  obtain ⟨j,j₀,j₁,coord⟩ := firstCMShiftActualEmbedN7 f g
  refine ⟨j,j₀,j₁,?_,?_⟩
  · rw [j₀,coord (T (1,0)),e₀]
  · rw [j₁,coord (T (0,1)),e₁]

#print axioms firstCMShiftActualEmbedRowsN7
end Q484.Crystal.NeroFirstCopy
