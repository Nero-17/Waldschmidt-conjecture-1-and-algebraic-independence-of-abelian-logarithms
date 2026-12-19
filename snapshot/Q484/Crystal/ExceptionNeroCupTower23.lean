import Q484.Crystal.ExceptionNeroCupN7Refine

namespace Q484.Crystal.NeroFirstCopy

theorem cupN7_refinedLayer23 {R C T V D : Type*} [CommRing R] [CommRing C]
    [CommRing T] [CommRing V] [CommRing D] [Algebra R C] [Algebra R T]
    [Algebra R V] [Algebra R D]
    (i : T →ₗ[R] D) (j : V →ₗ[R] D) (f : C →ₗ[R] T) (res : T →ₗ[R] R)
    (cover : ∀ x v, i x = j v → ∃ c, f c = x)
    (split : ∀ z : D, ∃ x v, z = i x - j v)
    (vanish : ∀ c, res (f c) = 0)
    (δ : Derivation R D D) (δT : Derivation R T T) (δV : Derivation R V V)
    (hi : ∀ x, δ (i x) = i (δT x)) (hj : ∀ v, δ (j v) = j (δV v))
    (ex : ∀ x, res (δT x) = 0)
    (w : D) (m : R) (t : T) (v : V) (z : D)
    (read : ∀ F : D →ₗ[R] R, (∀ a, F (i a) = res a) →
      (∀ b, F (j b) = 0) → (∀ d, F (δ d) = 0) → F w = m)
    (ord : res t = -3) (relation : (-3 : R) • w = i t + j v + δ z) :
    (-3 : R) * m = -3 := by
  obtain ⟨F,ri,rj,exactD,_⟩ := cupN7_refine i j f res cover split vanish δ δT δV hi hj ex
  have h := congrArg F relation
  rw [map_smul,smul_eq_mul,read F ri rj exactD,map_add,map_add,ri,rj,exactD,
    add_zero,add_zero,ord] at h
  exact h

#print axioms cupN7_refinedLayer23

end Q484.Crystal.NeroFirstCopy
