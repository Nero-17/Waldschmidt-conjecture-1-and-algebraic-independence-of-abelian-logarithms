import JTorJoin

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

/-- Uniform exceptional shifts for a finite family evaluated at the same row. -/
theorem fw_bad_shifts_union {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L] {Idx : Type*} [Fintype Idx]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (d k : ℕ)
    (Z : Idx → Set (incidencePower (Fin k) A.variety).left)
    (h : ∀ j, ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Fin k → (Over.mk s ⟶ A.variety),
      ∃ T : Finset (Fin k → (Over.mk s ⟶ A.variety)),
        (∀ u : Fin k → (Over.mk s ⟶ A.variety), u ∈ T ↔
          (∀ i, u i ^ N = b i ^ N) ∧
          (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈ Z j) ∧
        T.card ≤ C * N ^ (2*d)) :
    ∃ C : Idx → ℕ, ∀ N : ℕ, 0 < N → ∀ b : Fin k → (Over.mk s ⟶ A.variety),
      ∃ B : Finset (Fin k → (Over.mk s ⟶ A.variety)),
        (∀ t : Fin k → (Over.mk s ⟶ A.variety), (∀ i, t i ^ N = 1) →
          (∃ j, (Pi.lift (fun i => t i * b i)).left (⊥ : PrimeSpectrum L) ∈ Z j) →
          t ∈ B) ∧ B.card ≤ (∑ j, C j) * N ^ (2*d) := by
  classical
  choose C hC using fun j => fw_bad_shifts A s d k (Z j) (h j)
  refine ⟨C, fun N hN b => ?_⟩
  choose B hB using fun j => hC j N hN b
  refine ⟨Finset.univ.biUnion B, ?_, ?_⟩
  · rintro t ht ⟨j, hj⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, (hB j).1 t ht hj⟩
  · rw [Finset.sum_mul]
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => (hB j).2)

end Q484.Local
