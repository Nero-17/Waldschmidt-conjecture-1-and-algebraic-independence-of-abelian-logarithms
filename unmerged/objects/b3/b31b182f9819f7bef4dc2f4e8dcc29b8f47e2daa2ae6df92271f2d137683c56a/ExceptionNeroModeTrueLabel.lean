import Q484.Crystal.ExceptionNeroModeTrue
namespace Q484.Crystal
open Finset

theorem exceptionNeroModeTrueLabel {D P Ω I : Type} [Fintype D] [DecidableEq D]
    [Fintype P] [DecidableEq P] [Fintype Ω] {N : ℕ} {m : D → ℕ}
    (e : (Σ a : D ⊕ P, Fin (neroPadSize m a)) ≃ Fin N)
    (port : D ⊕ P → I)
    (w : ℂ) (tag : ∀ a, Fin (m a) → Fin 4) (pad : P → Fin 4)
    (c : Ω → ℂ) (φ : Ω → ∀ a, ((Fin (m a) → Fin 2) → ℂ) →ₗ[ℂ] ℂ) :
    let p := neroConcreteNormalize (neroConcreteP w)
    let q := neroConcreteNormalize (neroConcreteQ w)
    (∀ ω a, φ ω a ∈ neroModeSpace p q (tag a)) →
    ∃ b : (∀ a : D ⊕ P, NeroBalanced (neroPadSize m a)) → ℂ,
      ∀ (s : I → ℂ), (∀ i, s i ≠ 0) →
      ∀ (B : I → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
        (A : I → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (X : I → NeroSL ℂ),
      (∀ i l, B i l * A i l = !![s i,0;0,(s i)⁻¹] * (neroModeMatrix p q l * (X i).val)) →
      ∀ x : (Fin N → Fin 2) → ℂ,
      (∑ u, b u * ∑ col : Fin N → Fin 2, x col * ∏ a, ∏ j,
        (B (port a) (neroPadTag tag pad a j) * A (port a) (neroPadTag tag pad a j))
          ((u a).val j) (col (e ⟨a,j⟩))) =
      (∑ ω, c ω • neroBlockRow e (neroPadRows w pad (φ ω)))
        (neroGridAction (fun j => port (e.symm j).1) X x) := by
  classical
  intro p q h
  obtain ⟨b,hb⟩ := exceptionNeroModeTrue e port w tag pad c φ h
  refine ⟨b, ?_⟩
  intro s hs B A X hBA x
  simpa only [Matrix.mul_one] using
    hb s hs (fun i l => B i l * A i l) (fun _ => 1) X
      (fun i l => by rw [Matrix.mul_one]; exact hBA i l) x

#print axioms exceptionNeroModeTrueLabel
end Q484.Crystal
