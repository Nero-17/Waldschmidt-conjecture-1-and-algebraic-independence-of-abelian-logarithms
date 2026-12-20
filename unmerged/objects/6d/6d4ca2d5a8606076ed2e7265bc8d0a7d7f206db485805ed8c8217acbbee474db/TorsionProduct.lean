import Q484.Local.SinglePowerCount

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

variable {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
  (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)

noncomputable def fwProductEquiv :
    (Over.mk s ⟶ incidencePower (Fin k) A.variety) ≃
      (Fin k → (Over.mk s ⟶ A.variety)) where
  toFun x i := x ≫ Pi.π (fun _ : Fin k => A.variety) i
  invFun u := Pi.lift u
  left_inv x := by
    apply Pi.hom_ext
    intro i
    rw [Pi.lift_comp_π]
  right_inv u := by
    funext i
    exact Pi.lift_comp_π u i

/-- Multiplication by N on the product is determined by all its projections. -/
noncomputable def fwProductPow (N : ℕ)
    (x : Over.mk s ⟶ incidencePower (Fin k) A.variety) :
    Over.mk s ⟶ incidencePower (Fin k) A.variety :=
  (fwProductEquiv A s k).symm (fun i => fwProductEquiv A s k x i ^ N)

theorem fwProductPow_proj (N : ℕ)
    (x : Over.mk s ⟶ incidencePower (Fin k) A.variety) (i : Fin k) :
    fwProductPow A s k N x ≫ Pi.π (fun _ : Fin k => A.variety) i =
      (x ≫ Pi.π (fun _ : Fin k => A.variety) i) ^ N := by
  exact congrFun ((fwProductEquiv A s k).apply_symm_apply
    (fun j => fwProductEquiv A s k x j ^ N)) i

theorem fwProductPow_iff (N : ℕ) (u b : Fin k → (Over.mk s ⟶ A.variety)) :
    fwProductPow A s k N (Pi.lift u) = fwProductPow A s k N (Pi.lift b) ↔
      ∀ i, u i ^ N = b i ^ N := by
  constructor
  · intro h i
    have e := congrArg (fun x : Over.mk s ⟶ incidencePower (Fin k) A.variety =>
      x ≫ Pi.π (fun _ : Fin k => A.variety) i) h
    simpa only [fwProductPow_proj, Pi.lift_comp_π] using e
  · intro h
    apply Pi.hom_ext
    intro i
    rw [fwProductPow_proj, fwProductPow_proj, Pi.lift_comp_π, Pi.lift_comp_π]
    exact h i

end Q484.Local
