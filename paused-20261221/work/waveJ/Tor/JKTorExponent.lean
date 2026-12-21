import JTorJoin

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

theorem fw_bad_shifts_product {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (g : ℕ) (hg : 0 < g)
    (Z : Set (incidencePower (Fin (g + 1)) A.variety).left)
    (h : ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Fin (g + 1) → (Over.mk s ⟶ A.variety),
      ∃ T : Finset (Fin (g + 1) → (Over.mk s ⟶ A.variety)),
        (∀ u : Fin (g + 1) → (Over.mk s ⟶ A.variety), u ∈ T ↔
          (∀ i, u i ^ N = b i ^ N) ∧
          (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈ Z) ∧
        T.card ≤ C * N ^ (2 * (g + (g + 1) * (g - 1)))) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Fin (g + 1) → (Over.mk s ⟶ A.variety),
      ∃ B : Finset (Fin (g + 1) → (Over.mk s ⟶ A.variety)),
        (∀ t : Fin (g + 1) → (Over.mk s ⟶ A.variety), (∀ i, t i ^ N = 1) →
          (Pi.lift (fun i => t i * b i)).left (⊥ : PrimeSpectrum L) ∈ Z →
          t ∈ B) ∧ B.card * N ^ 2 ≤ C * N ^ (2 * g * (g + 1)) := by
  obtain ⟨C, hC⟩ := fw_bad_shifts A s (g + (g + 1) * (g - 1)) (g + 1) Z h
  refine ⟨C, fun N hN b => ?_⟩
  obtain ⟨B, hB, hc⟩ := hC N hN b
  refine ⟨B, hB, (Nat.mul_le_mul_right (N ^ 2) hc).trans_eq ?_⟩
  have he : 2 * (g + (g + 1) * (g - 1)) + 2 = 2 * g * (g + 1) := by
    cases g with
    | zero => omega
    | succ n => simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
  rw [mul_assoc, ← pow_add, he]

end Q484.Local
