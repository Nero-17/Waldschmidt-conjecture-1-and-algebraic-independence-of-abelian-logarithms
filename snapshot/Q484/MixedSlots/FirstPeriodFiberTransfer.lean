import Mathlib

namespace Q484.MixedSlots
open Filter

theorem firstPeriodFiberTransfer {G P : Type} [Infinite P]
    (q ψ : G → P) (d : ℕ)
    (h : ∀ᶠ x in cofinite, q x = ψ x)
    (fib : ∀ᶠ y in cofinite, Nat.card {x // ψ x = y} = d) :
    ∃ y, Nat.card {x // q x = y} = d := by
  have bad : Set.Finite {x | ¬q x = ψ x} := h
  have avoid : ∀ᶠ y in cofinite, y ∉
      (q '' {x | ¬q x = ψ x}) ∪ (ψ '' {x | ¬q x = ψ x}) := by
    apply mem_cofinite.mpr
    exact ((bad.image q).union (bad.image ψ)).subset fun _ hn => Classical.byContradiction hn
  obtain ⟨y, hy, hd⟩ := (avoid.and fib).exists
  have eq : (fun x => q x = y) = (fun x => ψ x = y) := by
    funext x
    by_cases hx : q x = ψ x
    · rw [hx]
    · exact propext ⟨fun e => (hy (.inl ⟨x,hx,e⟩)).elim,
        fun e => (hy (.inr ⟨x,hx,e⟩)).elim⟩
  refine ⟨y, ?_⟩
  change Nat.card (Subtype (fun x => q x = y)) = d
  rw [eq]
  exact hd

#print axioms firstPeriodFiberTransfer
end Q484.MixedSlots
