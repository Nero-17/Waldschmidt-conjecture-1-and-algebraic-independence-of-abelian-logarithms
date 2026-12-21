import JKTorReindex

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

theorem fw_bad_shifts_fiber {K L : Type} [Field K] [NumberField K]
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
      ∀ (Grid Sample : Type) [Fintype Grid] [Fintype Sample]
        (t : Grid → Fin k → (Over.mk s ⟶ A.variety)) (label : Sample → Grid) (m : ℕ),
        Function.Injective t → (∀ j i, t j i ^ N = 1) →
        (∀ j, (Finset.univ.filter (fun x => label x = j)).card = m) →
        (Finset.univ.filter (fun x : Sample =>
          (Pi.lift (fun i => t (label x) i * b i)).left (⊥ : PrimeSpectrum L) ∈ Z)).card ≤
          C * N ^ (2*d) * m := by
  classical
  obtain ⟨C, hC⟩ := fw_bad_shifts_reindex A s d k Z h
  refine ⟨C, fun N hN b Grid Sample _ _ t label m hinj ht hf => ?_⟩
  let bad := Finset.univ.filter (fun j : Grid =>
    (Pi.lift (fun i => t j i * b i)).left (⊥ : PrimeSpectrum L) ∈ Z)
  let fiber := fun j : Grid => Finset.univ.filter (fun x => label x = j)
  apply le_trans (b := (bad.biUnion fiber).card)
  · apply Finset.card_le_card
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨label x,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  · apply le_trans Finset.card_biUnion_le
    have he : ∀ j, (fiber j).card = m := hf
    simp only [he, Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right m (hC N hN b Grid t hinj ht)

end Q484.Local
