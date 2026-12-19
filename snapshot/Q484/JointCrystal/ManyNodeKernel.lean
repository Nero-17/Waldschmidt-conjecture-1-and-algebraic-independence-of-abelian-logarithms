import Q484.JointCrystal.ManyNodeAnchor

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull MvPolynomial

variable {σ K : Type} [Field K] [CharZero K]

theorem manyNode_independent (L : Type) [Field L] [CharZero L] [Algebra L K]
    [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]
    (B : σ → Frame K)
    (test : ∀ p : MvPolynomial (Empty ⊕ Slots σ) ℚ,
      ∀ a : σ → Fin 5 → ℕ, manyAnchorValue p a ≠ 0 →
        aeval (manyEntries Empty.elim B) p ≠ 0) :
    AlgebraicIndependent L (freeEntries Empty.elim B) := by
  apply many_independent L
  intro p n z hn
  rw [show (fun i => (n i : ℂ)) = (Empty.elim : Empty → ℂ) from
    funext fun i => i.elim] at hn
  obtain ⟨a,ha⟩ := manyAnchorValue_exists p _ (fun _ => fiveShears_det _) hn
  exact test p a ha

theorem manyNode_kernel (L : Type) [Field L] [CharZero L] [Algebra L K]
    [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]
    (B : σ → Frame K) (hB : ∀ s, (B s).det = 1)
    (test : ∀ p : MvPolynomial (Empty ⊕ Slots σ) ℚ,
      ∀ a : σ → Fin 5 → ℕ, manyAnchorValue p a ≠ 0 →
        aeval (manyEntries Empty.elim B) p ≠ 0)
    (p : MvPolynomial (Slots σ) L) :
    aeval (entries B) p = 0 ↔ p ∈ Ideal.span (Set.range (manyDet (σ := σ) L)) :=
  many_kernel hB (many_standard (manyNode_independent L B test)) p

end Q484.JointCrystal
