import Q484.Refs25.TorsionProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

variable {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
  (s : Spec (.of L) ⟶ Spec (.of K)) (k N : ℕ)

noncomputable def fwProductTorsionEquiv :
    {x : Over.mk s ⟶ incidencePower (Fin k) A.variety //
      fwProductPow A s k N x = (fwProductEquiv A s k).symm (fun _ => 1)} ≃
      (Fin k → {x : Over.mk s ⟶ A.variety // x ^ N = 1}) := by
  let E := fwProductEquiv A s k
  exact {
    toFun := fun x i => ⟨E x.val i, congrFun (E.symm.injective
      (show E.symm (fun j => E x.val j ^ N) = E.symm (fun _ => 1) from x.property)) i⟩
    invFun := fun u => ⟨E.symm (fun i => (u i).val), by
      change E.symm (fun j => E (E.symm (fun i => (u i).val)) j ^ N) = E.symm (fun _ => 1)
      rw [Equiv.apply_symm_apply]
      exact congrArg E.symm (funext fun i => (u i).property)⟩
    left_inv := fun x => Subtype.ext (E.symm_apply_apply x.val)
    right_inv := fun u => funext fun i =>
      Subtype.ext (congrFun (E.apply_symm_apply (fun j => (u j).val)) i)
  }

theorem fwProductTorsion_surjective (i : Fin k) :
    Function.Surjective (fun x => fwProductTorsionEquiv A s k N x i) := by
  intro y
  obtain ⟨x, hx⟩ := (fwProductTorsionEquiv A s k N).surjective (fun _ => y)
  exact ⟨x, congrFun hx i⟩

end Q484.Local
