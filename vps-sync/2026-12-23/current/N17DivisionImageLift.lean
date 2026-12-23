import Mathlib

namespace Q484.N17
variable {G H Label : Type*} [AddCommGroup G] [AddCommGroup H]

theorem divisionImageLift (N n₀ : ℕ) (_hN : 0 < N) (φ : G →+ H)
    (R P : G) (hP : N • P = n₀ • R)
    (label : Label → G) (torsion : ∀ j, N • label j = 0)
    (cover : ∀ y : H, N • y = 0 → ∃ j, φ (label j) = y)
    (x : H) (hx : N • x = n₀ • φ R) :
    ∃ j : Label, N • (P + label j) = n₀ • R ∧ φ (P + label j) = x ∧
      (Function.Injective (φ ∘ label) → ∀ i, φ (P + label i) = x → i = j) := by
  have hdiff : N • (x - φ P) = 0 := by
    have hmap : N • φ P = n₀ • φ R := by rw [← map_nsmul, hP, map_nsmul]
    rw [smul_sub, hx, hmap, sub_self]
  obtain ⟨j,hj⟩ := cover (x - φ P) hdiff
  have him : φ (P + label j) = x := by
    rw [map_add, hj, add_comm, sub_add_cancel]
  refine ⟨j, ?_, him, ?_⟩
  · rw [smul_add, hP, torsion, add_zero]
  · intro hinj i hi
    have heq := hi.trans him.symm
    rw [map_add, map_add] at heq
    exact hinj (add_left_cancel heq)
end Q484.N17
