import Q484.Crystal.ExceptionNeroFirstCMShiftUTRef23

namespace Q484.Crystal.NeroFirstCopy

theorem refModelUTRead23 {K H R X : Type*} [Field K]
    [AddCommGroup H] [Module K H] [AddCommGroup R] [Module K R]
    [AddCommGroup X] [Module K X]
    (cm : H ≃ₗ[K] R) (g : (K × K) ≃ₗ[K] H)
    (U : Module.End K H) (P : Module.End K R)
    (yc : X ≃ₗ[K] H) (a : X → R)
    (read : ∀ x, cm (yc x) = a x)
    (h₀ : cm (U (g (1,0))) = P (cm (g (1,0))))
    (h₁ : cm (U (g (0,1))) = P (cm (g (0,1)))) :
    ∀ x, cm (U (yc x)) = P (a x) := by
  intro x
  have columns (b c : K) : cm (U (g (b,c))) = P (cm (g (b,c))) := by
    have split : (b,c) = b • ((1,0) : K × K) + c • ((0,1) : K × K) := by
      ext <;> simp
    rw [split]
    simp only [map_add, map_smul, h₀, h₁]
  have h := columns (g.symm (yc x)).1 (g.symm (yc x)).2
  change cm (U (g (g.symm (yc x)))) = P (cm (g (g.symm (yc x)))) at h
  rw [LinearEquiv.apply_symm_apply, read] at h
  exact h

#print axioms refModelUTRead23
end Q484.Crystal.NeroFirstCopy
