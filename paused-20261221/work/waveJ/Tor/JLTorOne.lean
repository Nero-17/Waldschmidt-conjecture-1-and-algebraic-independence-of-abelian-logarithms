import JKTorSingle

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

variable {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
  (s : Spec (.of L) ⟶ Spec (.of K)) (N : ℕ)

noncomputable def fwTorsionOneEquiv :
    {t : Over.mk s ⟶ A.variety // t ^ N = 1} ≃
    (Fin 1 → {t : Over.mk s ⟶ A.variety // t ^ N = 1}) where
  toFun t _ := t
  invFun u := u 0
  left_inv _ := rfl
  right_inv u := funext fun i => congrArg u (Subsingleton.elim 0 i)

theorem fwTorsionOneUnit :
    fwTorsionOneEquiv A s N ⟨1, one_pow N⟩ =
      (fun _ => ⟨1, one_pow N⟩) := rfl

theorem fwTorsionOneBad (Z : Set A.variety.left) (b : Over.mk s ⟶ A.variety)
    (t : {t : Over.mk s ⟶ A.variety // t ^ N = 1}) :
    (Pi.lift (fun i : Fin 1 => (fwTorsionOneEquiv A s N t i).val * b)).left
        (⊥ : PrimeSpectrum L) ∈ (Pi.π (fun _ : Fin 1 => A.variety) 0).left ⁻¹' Z ↔
      (t.val * b).left (⊥ : PrimeSpectrum L) ∈ Z := by
  change (Pi.lift (fun _ : Fin 1 => t.val * b) ≫
    Pi.π (fun _ : Fin 1 => A.variety) 0).left (⊥ : PrimeSpectrum L) ∈ Z ↔ _
  rw [Pi.lift_comp_π]

theorem fwTorsionOneBadFull (Z : Set A.variety.left) (b : Over.mk s ⟶ A.variety)
    (B : Finset (Over.mk s ⟶ A.variety))
    (hm : ∀ t : Over.mk s ⟶ A.variety, t ∈ B ↔
      t ≠ 1 ∧ t ^ N = 1 ∧ (t * b).left (⊥ : PrimeSpectrum L) ∈ Z)
    (t : {t : Over.mk s ⟶ A.variety // t ^ N = 1}) :
    (Pi.lift (fun i : Fin 1 => (fwTorsionOneEquiv A s N t i).val * b)).left
        (⊥ : PrimeSpectrum L) ∈ (Pi.π (fun _ : Fin 1 => A.variety) 0).left ⁻¹' Z ↔
      t.val ∈ B ∨ (t.val = 1 ∧ b.left (⊥ : PrimeSpectrum L) ∈ Z) := by
  rw [fwTorsionOneBad, hm]
  by_cases h : t.val = 1
  · simp [h]
  · simp [h, t.property]

end Q484.Local
