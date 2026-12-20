import JKIncidence
import JLShiftSplit

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

abbrev ShiftSubsetTest (draws k : ℕ) :=
  ↥(Finset.powersetCard k (Finset.univ : Finset (Fin draws)))

noncomputable def shiftSubsetIndex {draws k : ℕ} (t : ShiftSubsetTest draws k) :
    Fin k ↪ Fin draws :=
  t.val.orderEmbOfFin (Finset.mem_powersetCard.mp t.property).2 |>.toEmbedding

theorem fw_incidence_subset_sample {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (g : ℕ) (hg : 0 < g)
    (Z : Set (incidencePower (Fin (g + 1)) A.variety).left)
    (h : ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Fin (g + 1) → (Over.mk s ⟶ A.variety),
      ∃ T : Finset (Fin (g + 1) → (Over.mk s ⟶ A.variety)),
        (∀ u : Fin (g + 1) → (Over.mk s ⟶ A.variety), u ∈ T ↔
          (∀ i, u i ^ N = b i ^ N) ∧
          (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈ Z) ∧
        T.card ≤ C * N ^ (2 * (g + (g + 1) * (g - 1)))) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ (draws : ℕ) (Grid : Type) [Fintype Grid]
      (shift : Grid → (Over.mk s ⟶ A.variety)),
      Function.Injective shift → (∀ x, shift x ^ N = 1) →
      Fintype.card Grid = N ^ (2*g) →
      ∀ b : Fin draws → (Over.mk s ⟶ A.variety),
        (∑ t : ShiftSubsetTest draws (g+1),
          (Finset.univ.filter (fun x : Fin draws → Grid =>
            (Pi.lift (fun i => shift (x (shiftSubsetIndex t i)) * b (shiftSubsetIndex t i))).left
              (⊥ : PrimeSpectrum L) ∈ Z)).card) * N^2 ≤
          draws.choose (g+1) * C * Fintype.card (Fin draws → Grid) := by
  obtain ⟨C, hC⟩ := fw_incidence_sample A s g hg Z h
  refine ⟨C, ?_⟩
  intro N hN draws Grid _ shift hi ht hc b
  have count : Fintype.card (ShiftSubsetTest draws (g+1)) = draws.choose (g+1) := by
    change Fintype.card ↥((Finset.univ : Finset (Fin draws)).powersetCard (g+1)) =
      draws.choose (g+1)
    simp only [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← count]
  exact hC N hN Grid (Fin (draws - (g+1)) → Grid) (Fin draws → Grid)
    (ShiftSubsetTest draws (g+1)) shift hi ht hc
    (fun t => shiftSplitFixed (shiftSubsetIndex t) Grid)
    (fun t i => b (shiftSubsetIndex t i))

end Q484.Local
#print axioms Q484.Local.fw_incidence_subset_sample
