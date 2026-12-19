import Q484.Crystal.RefModelUTRead23

namespace Q484.Crystal.NeroFirstCopy

theorem refModelUTCrystal23 {K H R X : Type*} [Field K]
    [AddCommGroup H] [Module K H] [AddCommGroup R] [Module K R]
    [AddCommGroup X] [Module K X]
    (cm : H ≃ₗ[K] R) (g : (K × K) ≃ₗ[K] H)
    (U : Module.End K H) (P : Module.End K R)
    (yc : X ≃ₗ[K] H) (a : X → R)
    (read : ∀ x, cm (yc x) = a x)
    (h₀ : cm (U (g (1,0))) = P (cm (g (1,0))))
    (h₁ : cm (U (g (0,1))) = P (cm (g (0,1))))
    (T : Module.End K X) (act : ∀ x, a (T x) = P (a x)) :
    ∀ x, yc (T x) = U (yc x) := by
  intro x
  apply cm.injective
  exact ((read (T x)).trans (act x)).trans
    (refModelUTRead23 cm g U P yc a read h₀ h₁ x).symm

#print axioms refModelUTCrystal23
end Q484.Crystal.NeroFirstCopy
