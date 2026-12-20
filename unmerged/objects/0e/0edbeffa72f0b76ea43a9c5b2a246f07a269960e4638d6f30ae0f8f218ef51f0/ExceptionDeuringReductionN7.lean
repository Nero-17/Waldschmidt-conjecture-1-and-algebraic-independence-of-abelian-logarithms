import Mathlib
namespace Q484.Crystal.NeroFirstCopy

theorem firstDeuringReductionN7 {O M k K : Type*}
    [CommRing O] [Field M] [Field k] [Field K] [Algebra O M] [Algebra k K]
    {R S : Subalgebra O M} {A B : Subalgebra k K}
    (y : M) (Y : K) (f : R →+* A) (g : S →+* B)
    (compat : ∀ (n : ℕ) (a : R) (b : S), (a : M) = y ^ n * (b : M) →
      (f a : K) = Y ^ n * (g b : K)) :
    ∃ red : M → K, (∀ a : R, red a.val = (f a : K)) ∧
      (∀ b : S, red b.val = (g b : K)) := by
  classical
  refine ⟨fun x => if ha : x ∈ R then (f ⟨x,ha⟩ : K) else
    if hb : x ∈ S then (g ⟨x,hb⟩ : K) else 0,?_,?_⟩
  · intro a
    dsimp only
    rw [dif_pos a.property]
  · intro b
    dsimp only
    by_cases ha : b.val ∈ R
    · rw [dif_pos ha]
      simpa only [pow_zero,one_mul] using
        compat 0 ⟨b.val,ha⟩ b (by simp only [pow_zero,one_mul])
    · rw [dif_neg ha,dif_pos b.property]

#print axioms firstDeuringReductionN7
end Q484.Crystal.NeroFirstCopy

