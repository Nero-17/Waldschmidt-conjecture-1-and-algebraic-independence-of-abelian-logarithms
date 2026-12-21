import JTorJoin
import JSTorRates

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

/-- A single fibre constant controls all translated finite-place tests,
including the identity shift, on every injectively labelled torsion grid. -/
theorem fw_finite_global {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K))
    (g : ℕ) (hg : 1 ≤ g) (Z : Set (incidencePower (Fin 1) A.variety).left)
    (h : ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Fin 1 → (Over.mk s ⟶ A.variety),
      ∃ T : Finset (Fin 1 → (Over.mk s ⟶ A.variety)),
        (∀ u : Fin 1 → (Over.mk s ⟶ A.variety), u ∈ T ↔
          (∀ i, u i ^ N = b i ^ N) ∧
          (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈ Z) ∧
        T.card ≤ C * N ^ (2 * (g - 1))) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ (Grid : Type) [Fintype Grid],
      Fintype.card Grid = N ^ (2 * g) →
      ∀ e : Grid ↪ (Over.mk s ⟶ A.variety), (∀ t, e t ^ N = 1) →
      ∀ b : Over.mk s ⟶ A.variety,
        let B := Finset.univ.filter (fun t : Grid =>
          (Pi.lift (fun _ : Fin 1 => e t * b)).left (⊥ : PrimeSpectrum L) ∈ Z)
        B.card ≤ C * N ^ (2 * (g - 1)) ∧
          (B.card : ℝ) / Fintype.card Grid ≤ (C : ℝ) / (N : ℝ)^2 := by
  obtain ⟨C, hC⟩ := fw_bad_shifts A s (g - 1) 1 Z h
  refine ⟨C, ?_⟩
  intro N hN Grid inst size e he b B
  obtain ⟨T, hT, hc⟩ := hC N hN (fun _ => b)
  have hB : B.card ≤ C * N ^ (2 * (g - 1)) := by
    refine le_trans (Finset.card_le_card_of_injOn
      (fun t : Grid => fun _ : Fin 1 => e t) ?_ ?_) hc
    · intro t ht
      exact hT _ (fun _ => he t) (Finset.mem_filter.mp ht).2
    · intro t _ u _ htu
      exact e.injective (congrFun htu 0)
  refine ⟨hB, ?_⟩
  rw [← fw_finite_ratio (Grid := Grid) (C := C)
    (M := C * N ^ (2 * (g - 1))) hg hN rfl size]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hB) (Nat.cast_nonneg _)

end Q484.Local
