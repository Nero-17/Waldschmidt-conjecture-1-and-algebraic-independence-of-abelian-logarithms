import JLTorDivision

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

theorem fwDivisionCons_surjective {K L : Type} [Field K] [Field L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (N : ℕ)
    (y b : Over.mk s ⟶ A.variety) (hb : b ^ N = y)
    {n : ℕ} (i : Fin (n + 1)) :
    Function.Surjective (fun x :
      {z : Over.mk s ⟶ A.variety // z ^ N = y} ×
      (Fin n → {t : Over.mk s ⟶ A.variety // t ^ N = 1}) =>
      Fin.cons (α := fun _ : Fin (n + 1) =>
        {t : Over.mk s ⟶ A.variety // t ^ N = 1})
        (fwDivisionLabel A s N y b hb x.1) x.2 i) := by
  intro t
  refine ⟨((fwDivisionLabel A s N y b hb).symm t, fun _ => t), ?_⟩
  cases i using Fin.cases with
  | zero => exact (fwDivisionLabel A s N y b hb).apply_symm_apply t
  | succ j => simp

end Q484.Local
