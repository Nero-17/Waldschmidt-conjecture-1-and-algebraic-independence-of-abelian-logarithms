import JKTorReindex

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

/-- Mark a division fibre by any one of its points. The marked point
gets the identity label, and every other label is determined uniquely. -/
theorem fw_marked_grid_count {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (d k : ℕ)
    (Z : Set (incidencePower (Fin k) A.variety).left)
    (h : ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Fin k → (Over.mk s ⟶ A.variety),
      ∃ T : Finset (Fin k → (Over.mk s ⟶ A.variety)),
        (∀ u : Fin k → (Over.mk s ⟶ A.variety), u ∈ T ↔
          (∀ i, u i ^ N = b i ^ N) ∧
          (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈ Z) ∧
        T.card ≤ C * N ^ (2*d)) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N →
      ∀ (Grid : Type) [Fintype Grid] (u : Grid → Fin k → (Over.mk s ⟶ A.variety))
        (mark : Grid), Function.Injective u →
        (∀ j i, u j i ^ N = u mark i ^ N) →
        ∀ b : Fin k → (Over.mk s ⟶ A.variety),
          (Finset.univ.filter (fun j : Grid =>
            (Pi.lift (fun i => (u j i / u mark i) * b i)).left
              (⊥ : PrimeSpectrum L) ∈ Z)).card ≤ C * N ^ (2*d) := by
  classical
  obtain ⟨C, hC⟩ := fw_bad_shifts_reindex A s d k Z h
  refine ⟨C, ?_⟩
  intro N hN Grid inst u mark hinj hpow b
  refine hC N hN b Grid (fun j i => u j i / u mark i) ?_ ?_
  · intro x y hxy
    apply hinj
    funext i
    have hi : u x i / u mark i = u y i / u mark i := congrFun hxy i
    rw [div_eq_mul_inv, div_eq_mul_inv] at hi
    exact mul_right_cancel hi
  · intro j i
    simp only [div_pow, hpow j i, div_self']

end Q484.Local
