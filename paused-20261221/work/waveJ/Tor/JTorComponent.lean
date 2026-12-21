import Q484.Refs25.TorsionComponents

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

theorem fw_component_internal_fibers {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)
    (W : Set (fwBase A s k)) (a : ℕ)
    (h : ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Over.mk s ⟶ incidencePower (Fin k) A.variety,
      fwEval A s k (fwProductEquiv A s k b) ∈ W →
      ∃ T : Finset (Over.mk s ⟶ incidencePower (Fin k) A.variety),
        (∀ x, x ∈ T ↔ fwProductPow A s k N x = fwProductPow A s k N b ∧
          fwEval A s k (fwProductEquiv A s k x) ∈ W) ∧ T.card ≤ C * N ^ (2*a)) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Over.mk s ⟶ incidencePower (Fin k) A.variety,
      ∃ T : Finset (Over.mk s ⟶ incidencePower (Fin k) A.variety),
        (∀ x, x ∈ T ↔ fwProductPow A s k N x = fwProductPow A s k N b ∧
          fwEval A s k (fwProductEquiv A s k x) ∈ W) ∧ T.card ≤ C * N ^ (2*a) := by
  classical
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun N hN b => ?_⟩
  by_cases hex : ∃ y : Over.mk s ⟶ incidencePower (Fin k) A.variety,
      fwProductPow A s k N y = fwProductPow A s k N b ∧
      fwEval A s k (fwProductEquiv A s k y) ∈ W
  · obtain ⟨y, he, hy⟩ := hex
    obtain ⟨T, hm, hc⟩ := hC N hN y hy
    refine ⟨T, fun x => ?_, hc⟩
    rw [hm x, he]
  · refine ⟨∅, fun x => ?_, by simp⟩
    exact iff_of_false (Finset.notMem_empty x) (fun hx => hex ⟨x, hx⟩)

end Q484.Local
