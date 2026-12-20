import JLTorDivision

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

variable {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
  (s : Spec (.of L) ⟶ Spec (.of K)) (N : ℕ) {k : ℕ}
  (y b : Fin k → (Over.mk s ⟶ A.variety)) (hb : ∀ i, b i ^ N = y i)

noncomputable def fwMarkedPower (b : Fin k → (Over.mk s ⟶ A.variety))
    (hb : ∀ i, b i ^ N = y i) :
    (∀ i : Fin k, {x : Over.mk s ⟶ A.variety // x ^ N = y i}) ≃
      (Fin k → {t : Over.mk s ⟶ A.variety // t ^ N = 1}) where
  toFun x i := fwDivisionLabel A s N (y i) (b i) (hb i) (x i)
  invFun t i := (fwDivisionLabel A s N (y i) (b i) (hb i)).symm (t i)
  left_inv x := funext fun i =>
    (fwDivisionLabel A s N (y i) (b i) (hb i)).symm_apply_apply (x i)
  right_inv t := funext fun i =>
    (fwDivisionLabel A s N (y i) (b i) (hb i)).apply_symm_apply (t i)

theorem fwMarkedPower_apply
    (x : ∀ i : Fin k, {x : Over.mk s ⟶ A.variety // x ^ N = y i}) (i : Fin k) :
    (fwMarkedPower A s N y b hb x i).val = (x i).val * (b i)⁻¹ := rfl

theorem fwMarkedPower_mark (i : Fin k) :
    (fwMarkedPower A s N y b hb (fun j => ⟨b j, hb j⟩) i).val = 1 :=
  fwDivisionLabel_mark A s N (y i) (b i) (hb i)

theorem fwMarkedPower_symm
    (t : Fin k → {t : Over.mk s ⟶ A.variety // t ^ N = 1}) (i : Fin k) :
    ((fwMarkedPower A s N y b hb).symm t i).val = (t i).val * b i := rfl

theorem fwMarkedPower_symm_unit (i : Fin k) :
    ((fwMarkedPower A s N y b hb).symm (fun _ => ⟨1, one_pow N⟩) i).val = b i :=
  one_mul (b i)

end Q484.Local
