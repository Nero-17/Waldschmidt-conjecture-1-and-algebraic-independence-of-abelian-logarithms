import JTorJoin

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

theorem fw_bad_shifts_filter {K L : Type} [Field K] [NumberField K]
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
      ∀ S : Finset (Fin k → (Over.mk s ⟶ A.variety)),
        (∀ t ∈ S, ∀ i, t i ^ N = 1) →
        (S.filter (fun t : Fin k → (Over.mk s ⟶ A.variety) =>
          (Pi.lift (fun i : Fin k => t i * b i) :
            Over.mk s ⟶ incidencePower (Fin k) A.variety).left
              (⊥ : PrimeSpectrum L) ∈ Z)).card ≤
          C * N ^ (2*d) := by
  obtain ⟨C, hC⟩ := fw_bad_shifts A s d k Z h
  refine ⟨C, fun N hN b S hS => ?_⟩
  obtain ⟨B, hB, hc⟩ := hC N hN b
  refine le_trans (Finset.card_le_card ?_) hc
  intro t ht
  obtain ⟨hm, hz⟩ := Finset.mem_filter.mp ht
  exact hB t (hS t hm) hz

end Q484.Local
