import JPTorSample
import JPShiftFactors
import JMShiftIncidence

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

/-- Manuscript line 920. The torsion injection, row equivalence and geometric
incidence bound remain inputs. All factors read the same ordered sample. -/
theorem fw_marked_factor_incidence {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (g : ℕ) (hg : 0 < g)
    (Z : Set (incidencePower (Fin (g + 1)) A.variety).left)
    (h : ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Fin (g + 1) → (Over.mk s ⟶ A.variety),
      ∃ T : Finset (Fin (g + 1) → (Over.mk s ⟶ A.variety)),
        (∀ u : Fin (g + 1) → (Over.mk s ⟶ A.variety), u ∈ T ↔
          (∀ i, u i ^ N = b i ^ N) ∧
          (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈ Z) ∧
        T.card ≤ C * N ^ (2 * (g + (g + 1) * (g - 1)))) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ (draws n : ℕ) (Grid Row : Type)
      [Fintype Grid] [Fintype Row] (v : Row ≃ (Fin (n+1) → Grid))
      (shift : Grid → (Over.mk s ⟶ A.variety)),
      Function.Injective shift → (∀ x, shift x ^ N = 1) →
      Fintype.card Grid = N ^ (2*g) →
      ∀ b : Fin (n+1) → Fin draws → (Over.mk s ⟶ A.variety),
        (∑ p : Fin (n+1) × ShiftSubsetTest draws (g+1),
          (Finset.univ.filter (fun x : Fin draws → Row =>
            (Pi.lift (fun j => shift (v (x (shiftSubsetIndex p.2 j)) p.1) *
              b p.1 (shiftSubsetIndex p.2 j))).left (⊥ : PrimeSpectrum L) ∈ Z)).card) *
          N^2 ≤ (n+1) * draws.choose (g+1) * C * Fintype.card (Fin draws → Row) := by
  obtain ⟨C, hC⟩ := fw_incidence_sample A s g hg Z h
  refine ⟨C, ?_⟩
  intro N hN draws n Grid Row _ _ v shift hi ht hc b
  let family := fun (i : Fin (n+1)) (t : ShiftSubsetTest draws (g+1)) =>
    Finset.univ.filter (fun x : Fin draws → Row =>
      (Pi.lift (fun j => shift (v (x (shiftSubsetIndex t j)) i) *
        b i (shiftSubsetIndex t j))).left (⊥ : PrimeSpectrum L) ∈ Z)
  have count : Fintype.card (Fin (n+1) × ShiftSubsetTest draws (g+1)) =
      (n+1) * draws.choose (g+1) := by
    rw [Fintype.card_prod, Fintype.card_fin, ShiftSubsetTest, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← count]
  refine shift_factor_bound family N C ?_
  intro i
  exact hC N hN Grid ((Fin (g+1) → Fin n → Grid) × (Fin (draws - (g+1)) → Row))
    (Fin draws → Row) (ShiftSubsetTest draws (g+1)) shift hi ht hc
    (fun t => fwMarkedSample v (shiftSubsetIndex t) i)
    (fun t j => b i (shiftSubsetIndex t j))

end Q484.Local
