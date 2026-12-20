import JKTorReindex

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

theorem fw_bad_shifts_inverse {K L : Type} [Field K] [NumberField K]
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
          (Pi.lift (fun i => (t j i)⁻¹ * b i)).left (⊥ : PrimeSpectrum L) ∈ Z)).card ≤
          C * N ^ (2*d) := by
  obtain ⟨C, hC⟩ := fw_bad_shifts_reindex A s d k Z h
  refine ⟨C, ?_⟩
  intro N hN b Sample inst t hinj ht
  refine hC N hN b Sample (fun j i => (t j i)⁻¹) ?_ ?_
  · intro j l he
    apply hinj
    funext i
    exact inv_injective (congrFun he i)
  · intro j i
    rw [inv_pow, ht j i, inv_one]

theorem fw_bad_shifts_inverse_card {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)
    (Z : Set (incidencePower (Fin k) A.variety).left)
    (b : Fin k → (Over.mk s ⟶ A.variety))
    (S : Finset (Fin k → (Over.mk s ⟶ A.variety)))
    (stable : ∀ t ∈ S, (fun i => (t i)⁻¹) ∈ S) :
    (S.filter (fun t : Fin k → (Over.mk s ⟶ A.variety) =>
      (Pi.lift (fun i => (t i)⁻¹ * b i) :
        Over.mk s ⟶ incidencePower (Fin k) A.variety).left (⊥ : PrimeSpectrum L) ∈ Z)).card =
    (S.filter (fun t : Fin k → (Over.mk s ⟶ A.variety) =>
      (Pi.lift (fun i => t i * b i) :
        Over.mk s ⟶ incidencePower (Fin k) A.variety).left (⊥ : PrimeSpectrum L) ∈ Z)).card := by
  refine Finset.card_bij (fun t _ i => (t i)⁻¹) ?_ ?_ ?_
  · intro t ht
    obtain ⟨hs, hz⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨stable t hs, hz⟩
  · intro t _ u _ he
    funext i
    exact inv_injective (congrFun he i)
  · intro u hu
    obtain ⟨hs, hz⟩ := Finset.mem_filter.mp hu
    refine ⟨fun i => (u i)⁻¹, Finset.mem_filter.mpr ⟨stable u hs, ?_⟩, ?_⟩
    · simpa only [inv_inv] using hz
    · funext i
      exact inv_inv (u i)

end Q484.Local
