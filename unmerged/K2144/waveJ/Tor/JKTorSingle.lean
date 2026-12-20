import JTorJoin

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

theorem fw_bad_shifts_single {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (d : ℕ)
    (Z : Set A.variety.left)
    (h : ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Fin 1 → (Over.mk s ⟶ A.variety),
      ∃ T : Finset (Fin 1 → (Over.mk s ⟶ A.variety)),
        (∀ u : Fin 1 → (Over.mk s ⟶ A.variety), u ∈ T ↔
          (∀ i, u i ^ N = b i ^ N) ∧
          (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈
            (Pi.π (fun _ : Fin 1 => A.variety) 0).left ⁻¹' Z) ∧
        T.card ≤ C * N ^ (2*d)) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Over.mk s ⟶ A.variety,
      ∃ B : Finset (Over.mk s ⟶ A.variety),
        (∀ t : Over.mk s ⟶ A.variety, t ∈ B ↔
          t ≠ 1 ∧ t ^ N = 1 ∧ (t * b).left (⊥ : PrimeSpectrum L) ∈ Z) ∧
        B.card ≤ C * N ^ (2*d) := by
  classical
  obtain ⟨C, hC⟩ := fw_bad_shifts A s d 1
    ((Pi.π (fun _ : Fin 1 => A.variety) 0).left ⁻¹' Z) h
  refine ⟨C, fun N hN b => ?_⟩
  obtain ⟨B, hm, hc⟩ := hC N hN (fun _ => b)
  refine ⟨(B.image (fun u => u 0)).filter (fun t =>
    t ≠ 1 ∧ t ^ N = 1 ∧ (t * b).left (⊥ : PrimeSpectrum L) ∈ Z), ?_,
    (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hc)⟩
  intro t
  rw [Finset.mem_filter]
  refine ⟨fun ht => ht.2, fun ht => ⟨?_, ht⟩⟩
  refine Finset.mem_image.mpr ⟨fun _ => t, ?_, rfl⟩
  apply hm _ (fun _ => ht.2.1)
  change (Pi.lift (fun _ : Fin 1 => t * b) ≫
    Pi.π (fun _ : Fin 1 => A.variety) 0).left (⊥ : PrimeSpectrum L) ∈ Z
  rw [Pi.lift_comp_π]
  exact ht.2.2

end Q484.Local
