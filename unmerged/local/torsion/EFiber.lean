import Q484.Refs25.GeometricSources

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open Q484.Projection Q484.Projection.ProjectiveChart Q484.Division
open Q484.Readout Q484.TangentBase Q484.Spread CategoryTheory.Limits
open scoped CategoryTheory.MonObj Classical

namespace Q484.Refs25

theorem fanWanFiberToFinset {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)
    (W : Set (fwBase A s k)) (a : ℕ)
    (h : ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Over.mk s ⟶ incidencePower (Fin k) A.variety,
      let S := {x : Over.mk s ⟶ incidencePower (Fin k) A.variety |
        fwProductPow A s k N x = fwProductPow A s k N b ∧
        fwEval A s k (fwProductEquiv A s k x) ∈ W}
      S.Finite ∧ S.ncard ≤ C * N ^ (2*a)) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Over.mk s ⟶ incidencePower (Fin k) A.variety,
      ∃ T : Finset (Over.mk s ⟶ incidencePower (Fin k) A.variety),
        (∀ x : Over.mk s ⟶ incidencePower (Fin k) A.variety, x ∈ T ↔
          fwProductPow A s k N x = fwProductPow A s k N b ∧
          fwEval A s k (fwProductEquiv A s k x) ∈ W) ∧
        T.card ≤ C * N ^ (2*a) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun N hN b => ?_⟩
  obtain ⟨hf, hc⟩ := hC N hN b
  refine ⟨hf.toFinset, fun x => hf.mem_toFinset, ?_⟩
  simpa only [Set.ncard_eq_toFinset_card _ hf] using hc

end Q484.Refs25
