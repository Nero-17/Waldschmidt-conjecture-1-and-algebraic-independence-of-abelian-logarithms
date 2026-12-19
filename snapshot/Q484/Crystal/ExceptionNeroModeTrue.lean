import Q484.Crystal.ExceptionNeroWeightTrue
import Q484.Crystal.ExceptionNeroConcreteMate

namespace Q484.Crystal
open Finset

theorem exceptionNeroModeTrue {D P Ω I : Type} [Fintype D] [DecidableEq D]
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
        (A : I → Matrix (Fin 2) (Fin 2) ℂ) (X : I → NeroSL ℂ),
      (∀ i l, B i l * A i = !![s i,0;0,(s i)⁻¹] * (neroModeMatrix p q l * (X i).val)) →
      ∀ x : (Fin N → Fin 2) → ℂ,
      (∑ u, b u * ∑ col : Fin N → Fin 2, x col * ∏ a, ∏ j,
        (B (port a) (neroPadTag tag pad a j) * A (port a))
          ((u a).val j) (col (e ⟨a,j⟩))) =
      (∑ ω, c ω • neroBlockRow e (neroPadRows w pad (φ ω)))
        (neroGridAction (fun j => port (e.symm j).1) X x) := by
  classical
  intro p q h
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (exceptionNeroModePadded e w tag pad c φ h)
  refine ⟨b, ?_⟩
  intro s hs B A X hBA x
  rw [← hb]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun u _ => congrArg (fun t => b u * t) ?_
  exact exceptionNeroWeightTrueRead e port (neroPadTag tag pad) u p q s hs
    (fun i l => B i l * A i) X hBA x

#print axioms exceptionNeroModeTrue
end Q484.Crystal
