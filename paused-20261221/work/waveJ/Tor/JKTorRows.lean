import JTorJoin

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

theorem fw_bad_shifts_rows {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (d k : ℕ)
    (Z : Set (incidencePower (Fin k) A.variety).left)
    (h : ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Fin k → (Over.mk s ⟶ A.variety),
      ∃ T : Finset (Fin k → (Over.mk s ⟶ A.variety)),
        (∀ u : Fin k → (Over.mk s ⟶ A.variety), u ∈ T ↔
          (∀ i, u i ^ N = b i ^ N) ∧
          (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈ Z) ∧
        T.card ≤ C * N ^ (2*d)) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ (Row : Type*) [Fintype Row]
      (b : Row → Fin k → (Over.mk s ⟶ A.variety)),
      ∃ B : Finset (Fin k → (Over.mk s ⟶ A.variety)),
        (∀ t : Fin k → (Over.mk s ⟶ A.variety), (∀ i, t i ^ N = 1) →
          (∃ j, (Pi.lift (fun i => t i * b j i)).left (⊥ : PrimeSpectrum L) ∈ Z) →
          t ∈ B) ∧ B.card ≤ Fintype.card Row * (C * N ^ (2*d)) := by
  classical
  obtain ⟨C, hC⟩ := fw_bad_shifts A s d k Z h
  refine ⟨C, ?_⟩
  intro N hN Row inst b
  choose B hB using fun j => hC N hN (b j)
  refine ⟨Finset.univ.biUnion B, ?_, ?_⟩
  · rintro t ht ⟨j, hj⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, (hB j).1 t ht hj⟩
  · calc
      _ ≤ ∑ j, (B j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Row, C * N ^ (2*d) := Finset.sum_le_sum fun j _ => (hB j).2
      _ = _ := by simp

end Q484.Local
