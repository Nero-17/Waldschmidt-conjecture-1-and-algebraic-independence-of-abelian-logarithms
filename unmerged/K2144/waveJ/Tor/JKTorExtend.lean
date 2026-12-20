import JTorBase

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

/-- The incidence test for a translated row is unchanged on extending
the two factors separately. This applies to every shift and every row. -/
theorem fw_bad_shift_extend_iff {K L M : Type} [Field K] [Field L] [Field M]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K))
    (e : Spec (.of M) ⟶ Spec (.of L)) (k : ℕ)
    (Z : Set (incidencePower (Fin k) A.variety).left)
    (t b : Fin k → (Over.mk s ⟶ A.variety)) :
    (Pi.lift (fun i =>
      ((Over.homMk e rfl : Over.mk (e ≫ s) ⟶ Over.mk s) ≫ t i) *
      ((Over.homMk e rfl : Over.mk (e ≫ s) ⟶ Over.mk s) ≫ b i))).left
        (⊥ : PrimeSpectrum M) ∈ Z ↔
    (Pi.lift (fun i => t i * b i)).left (⊥ : PrimeSpectrum L) ∈ Z := by
  have h := fwEval_mem_extend A s e k Z (fun i => t i * b i)
  rw [fwEval_mem, fwEval_mem] at h
  simpa only [MonObj.comp_mul] using h

end Q484.Local
