import Q484.Refs25.TorsionBase

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local
noncomputable section

variable {K L M : Type} [Field K] [Field L] [Field M]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K))
    (t : Spec (.of M) ⟶ Spec (.of L)) (k : ℕ)

/-- Precomposition along a second field extension preserves incidence
    with every subset defined over the original field. -/
theorem fwEval_mem_extend
    (Z : Set (incidencePower (Fin k) A.variety).left)
    (u : Fin k → (Over.mk s ⟶ A.variety)) :
    fwEval A (t ≫ s) k
      (fun i => (Over.homMk t rfl : Over.mk (t ≫ s) ⟶ Over.mk s) ≫ u i) ∈
        fwClosed A (t ≫ s) k Z ↔
    fwEval A s k u ∈ fwClosed A s k Z := by
  rw [fwEval_mem, fwEval_mem]
  have h : Pi.lift (fun i =>
      (Over.homMk t rfl : Over.mk (t ≫ s) ⟶ Over.mk s) ≫ u i) =
      (Over.homMk t rfl : Over.mk (t ≫ s) ⟶ Over.mk s) ≫ Pi.lift u := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc]
    exact (Pi.lift_comp_π (fun j : Fin k =>
      (Over.homMk t rfl : Over.mk (t ≫ s) ⟶ Over.mk s) ≫ u j) i).trans
      (congrArg (fun f : Over.mk s ⟶ A.variety =>
        (Over.homMk t rfl : Over.mk (t ≫ s) ⟶ Over.mk s) ≫ f)
        (Pi.lift_comp_π u i)).symm
  rw [h]
  change (Pi.lift u).left (t (⊥ : PrimeSpectrum M)) ∈ Z ↔ _
  rw [show t (⊥ : PrimeSpectrum M) = (⊥ : PrimeSpectrum L) from
    Subsingleton.elim _ _]

end
end Q484.Local

