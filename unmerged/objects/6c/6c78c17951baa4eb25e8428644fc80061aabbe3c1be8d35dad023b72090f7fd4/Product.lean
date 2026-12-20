import Q484.Mixed.SchemeRemond

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry
noncomputable section
variable {K : Type} [Field K] {A : AbelianVariety K} {T : Type}

namespace ProductEnd

def pullPoints (u : productScheme A T ⟶ productScheme A T)
    (L : Type) [Field L] [Algebra K L] (x : productPoints A T L) :=
  (productSchemePoints A T L).symm (productSchemePoints A T L x ≫ u)

def preservesAddition (u : productScheme A T ⟶ productScheme A T) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] (x y : productPoints A T L),
    pullPoints u L (x + y) = pullPoints u L x + pullPoints u L y

theorem pull_eq (f : ProductEnd A T) (L : Type) [Field L] [Algebra K L]
    (x : productPoints A T L) : pullPoints f.morphism L x = f.points L x := by
  unfold pullPoints
  rw [f.eval, Equiv.symm_apply_apply]

theorem preserves (f : ProductEnd A T) : preservesAddition f.morphism := by
  intro L _ _ x y
  rw [f.pull_eq, f.pull_eq, f.pull_eq, map_add]

def ofMorphism (u : productScheme A T ⟶ productScheme A T)
    (h : preservesAddition u) : ProductEnd A T where
  morphism := u
  points L _ _ :=
    { toFun := pullPoints u L
      map_zero' := by
        have e := h L 0 0
        rw [zero_add] at e
        exact add_left_cancel ((add_zero _).trans e).symm
      map_add' := h L }
  eval L _ _ x := ((productSchemePoints A T L).apply_symm_apply
    (productSchemePoints A T L x ≫ u)).symm

theorem kernel_iff {Ω : Type} [Field Ω] [Algebra K Ω]
    (r : productPoints A T K) (t : productPoints A T Ω) :
    (∀ f : ProductEnd A T, f.points K r = 0 → f.points Ω t = 0) ↔
    (∀ u : productScheme A T ⟶ productScheme A T, preservesAddition u →
      productSchemePoints A T K r ≫ u = productSchemePoints A T K 0 →
      productSchemePoints A T Ω t ≫ u = productSchemePoints A T Ω 0) := by
  constructor
  · intro h u hu hr
    let f := ofMorphism u hu
    have e : f.points K r = 0 := by
      apply (productSchemePoints A T K).injective
      rw [← f.eval]
      exact hr
    change productSchemePoints A T Ω t ≫ f.morphism = _
    rw [f.eval, h f e]
  · intro h f hr
    apply (productSchemePoints A T Ω).injective
    rw [← f.eval]
    apply h f.morphism f.preserves
    rw [f.eval, hr]

end ProductEnd
end
end Q484.Mixed
