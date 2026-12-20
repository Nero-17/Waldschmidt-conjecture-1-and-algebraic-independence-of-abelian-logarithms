import Q484.Refs25.TorsionComponents

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

/-- The coset bound controls the bad shifts for each fixed row, uniformly
in the row. The level and the row are chosen after the constant. -/
theorem fw_bad_shifts {K L : Type} [Field K] [NumberField K]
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
      ∃ B : Finset (Fin k → (Over.mk s ⟶ A.variety)),
        (∀ t : Fin k → (Over.mk s ⟶ A.variety), (∀ i, t i ^ N = 1) →
          (Pi.lift (fun i => t i * b i)).left (⊥ : PrimeSpectrum L) ∈ Z →
          t ∈ B) ∧ B.card ≤ C * N ^ (2*d) := by
  classical
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun N hN b => ?_⟩
  obtain ⟨T, hm, hc⟩ := hC N hN b
  refine ⟨T.image (fun u i => u i * (b i)⁻¹), ?_, Finset.card_image_le.trans hc⟩
  intro t ht hz
  refine Finset.mem_image.mpr ⟨fun i => t i * b i, ?_, ?_⟩
  · refine (hm _).mpr ⟨fun i => ?_, hz⟩
    simp only [mul_pow, ht i, one_mul]
  · funext i
    exact mul_inv_cancel_right (t i) (b i)

end Q484.Local
