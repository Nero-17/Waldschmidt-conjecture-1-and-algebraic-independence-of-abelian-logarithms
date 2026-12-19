import Q484.Crystal.NormProgression
import Q484.Crystal.TraceFiberDegree

namespace Q484.CrystalFull
open Q484.Crystal

theorem descend72DegreeSource33 (p : ℕ) [Fact p.Prime] (t n r : ℤ)
    (h : t ^ 2 < 4 * n) :
    ∃ m : ℤ, m ≡ r [ZMOD (p : ℤ)] ∧
      0 < m ^ 2 + t * m + n ∧
      m ^ 2 + t * m + n ≡ r ^ 2 + t * r + n [ZMOD (p : ℤ)] ∧
      ∀ {P Q S : Type*} [AddGroup P] [AddGroup Q]
        (φ : P →+ Q) (x : Q), (φ ⁻¹' ({x} : Set Q)).Nonempty →
        (φ.ker ≃ S) → (Nat.card S : ℤ) = m ^ 2 + t * m + n →
        ∀ d : ℤ, d = (Nat.card (φ ⁻¹' ({x} : Set Q)) : ℤ) →
        ∀ b : ℤ, b ^ 2 ≠ d := by
  obtain ⟨m,hm,pos,ns,cong⟩ := norm_progression p t n r h
  refine ⟨m,hm,pos,cong,?_⟩
  intro P Q S instP instQ φ x hx e size d hd b
  rw [hd, trace_fiber_card φ x hx, Nat.card_congr e, size]
  exact ns b

#print axioms descend72DegreeSource33
end Q484.CrystalFull
