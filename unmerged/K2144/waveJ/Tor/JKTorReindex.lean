import JTorJoin

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

theorem fw_bad_shifts_reindex {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (d k : ℕ)
    (Z : Set (incidencePower (Fin k) A.variety).left)
    (h : ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Fin k → (Over.mk s ⟶ A.variety),
      ∃ T : Finset (Fin k → (Over.mk s ⟶ A.variety)),
        (∀ u : Fin k → (Over.mk s ⟶ A.variety), u ∈ T ↔
          (∀ i, u i ^ N = b i ^ N) ∧
          (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈ Z) ∧
        T.card ≤ C * N ^ (2*d)) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Fin k → (Over.mk s ⟶ A.variety),
      ∀ (Sample : Type) [Fintype Sample] (t : Sample → Fin k → (Over.mk s ⟶ A.variety)),
        Function.Injective t → (∀ j i, t j i ^ N = 1) →
        (Finset.univ.filter (fun j : Sample =>
          (Pi.lift (fun i => t j i * b i)).left (⊥ : PrimeSpectrum L) ∈ Z)).card ≤
          C * N ^ (2*d) := by
  classical
  obtain ⟨C, hC⟩ := fw_bad_shifts A s d k Z h
  refine ⟨C, fun N hN b Sample _ t hinj ht => ?_⟩
  obtain ⟨B, hm, hc⟩ := hC N hN b
  refine le_trans (Finset.card_le_card_of_injOn t ?_ hinj.injOn) hc
  intro j hj
  exact hm (t j) (ht j) (Finset.mem_filter.mp hj).2

end Q484.Local


