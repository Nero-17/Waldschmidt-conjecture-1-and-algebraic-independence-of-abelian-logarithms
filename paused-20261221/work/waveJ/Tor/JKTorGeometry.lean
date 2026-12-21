import JTorJoin
import Q484.Refs25.TorsionClosed
import Q484.Refs25.TorsionConcrete

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

/-- Uniform bad shifts on a closed set, including the empty incidence image.
Only the irreducible Fan–Wan estimate is required as a geometric input. -/
theorem fw_bad_shifts_closed {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L]
    (fw : ∀ (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)
      (W : Set (fwBase A s k)) (a : ℕ), IsClosed W → IsIrreducible W →
      topologicalKrullDim W = a →
      ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Over.mk s ⟶ incidencePower (Fin k) A.variety,
        ∃ T : Finset (Over.mk s ⟶ incidencePower (Fin k) A.variety),
          (∀ x : Over.mk s ⟶ incidencePower (Fin k) A.variety, x ∈ T ↔
            fwProductPow A s k N x = fwProductPow A s k N b ∧
            fwEval A s k (fwProductEquiv A s k x) ∈ W) ∧
          T.card ≤ C * N ^ (2*a))
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (d k : ℕ)
    (Z : Set (incidencePower (Fin k) A.variety).left)
    (hz : IsClosed Z) (hd : topologicalKrullDim Z ≤ d) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Fin k → (Over.mk s ⟶ A.variety),
      ∃ B : Finset (Fin k → (Over.mk s ⟶ A.variety)),
        (∀ t : Fin k → (Over.mk s ⟶ A.variety), (∀ i, t i ^ N = 1) →
          (Pi.lift (fun i => t i * b i)).left (⊥ : PrimeSpectrum L) ∈ Z →
          t ∈ B) ∧ B.card ≤ C * N ^ (2*d) := by
  by_cases h : Z.Nonempty
  · exact fw_bad_shifts A s d k Z
      (fw_cosets_of_components fw_baseDim fw_components fw A s d k Z hz h hd)
  · refine ⟨0, fun N _ b => ⟨∅, ?_, by simp⟩⟩
    intro t _ ht
    exact (h ⟨_, ht⟩).elim

end Q484.Local
