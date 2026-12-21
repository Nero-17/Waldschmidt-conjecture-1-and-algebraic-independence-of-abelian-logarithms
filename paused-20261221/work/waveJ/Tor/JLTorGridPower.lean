import JKTorReindex

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

theorem fw_bad_grid_power {K L : Type} [Field K] [NumberField K]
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
      ∀ (Grid : Type) [Fintype Grid] (t : Grid → (Over.mk s ⟶ A.variety)),
        Function.Injective t → (∀ j, t j ^ N = 1) → Fintype.card Grid = N ^ (2 * g) →
        (Finset.univ.filter (fun j : Fin (g + 1) → Grid =>
          (Pi.lift (fun i => t (j i) * b i)).left (⊥ : PrimeSpectrum L) ∈ Z)).card *
          N ^ 2 ≤ C * Fintype.card Grid ^ (g + 1) := by
  classical
  obtain ⟨C, hC⟩ := fw_bad_shifts_reindex A s (g + (g + 1) * (g - 1)) (g + 1) Z h
  refine ⟨C, fun N hN b Grid _ t hi ht hcard => ?_⟩
  have hinj : Function.Injective (fun j : Fin (g + 1) → Grid => fun i => t (j i)) := by
    intro j l e
    exact funext fun i => hi (congrFun e i)
  have hc := hC N hN b (Fin (g + 1) → Grid) (fun j i => t (j i)) hinj
    (fun j i => ht (j i))
  refine le_trans (Nat.mul_le_mul_right (N ^ 2) hc) ?_
  have he : 2 * (g + (g + 1) * (g - 1)) + 2 = 2 * g * (g + 1) := by
    cases g with
    | zero => omega
    | succ n => simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
  rw [hcard, mul_assoc, ← pow_add, he, pow_mul]

end Q484.Local
