import Q484.Mixed25.Product

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry
noncomputable section
variable {K : Type} [Field K] {A : AbelianVariety K} {T : Type}

/-- Product law on affine test schemes, including nonreduced algebras. -/
def affineProductLaw (R : Type) [CommRing R] [Algebra K R]
    (x y : algebraSpec K R ⟶ productScheme A T) :
    algebraSpec K R ⟶ productScheme A T :=
  Limits.prod.lift ((x ≫ Limits.prod.fst) * (y ≫ Limits.prod.fst))
    (schemeTorusPoints K R T
      ((schemeTorusPoints K R T).symm (x ≫ Limits.prod.snd) *
       (schemeTorusPoints K R T).symm (y ≫ Limits.prod.snd)))

def affineGroupEnd (u : productScheme A T ⟶ productScheme A T) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R]
    (x y : algebraSpec K R ⟶ productScheme A T),
    affineProductLaw R x y ≫ u = affineProductLaw R (x ≫ u) (y ≫ u)

set_option backward.isDefEq.respectTransparency false in
theorem affineProductLaw_field (L : Type) [Field L] [Algebra K L]
    (x y : productPoints A T L) :
    affineProductLaw L (productSchemePoints A T L x) (productSchemePoints A T L y) =
      productSchemePoints A T L (x + y) := by
  change affineProductLaw L
    (Limits.prod.lift x.1.toMul (schemeTorusPoints K L T x.2.toMul))
    (Limits.prod.lift y.1.toMul (schemeTorusPoints K L T y.2.toMul)) = _
  unfold affineProductLaw
  rw [Limits.prod.lift_fst, Limits.prod.lift_fst, Limits.prod.lift_snd,
    Limits.prod.lift_snd, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

theorem affineGroupEnd.onFields {u : productScheme A T ⟶ productScheme A T}
    (h : affineGroupEnd u) : ProductEnd.preservesAddition u := by
  intro L _ _ x y
  apply (productSchemePoints A T L).injective
  unfold ProductEnd.pullPoints
  rw [Equiv.apply_symm_apply, ← affineProductLaw_field, h, ← affineProductLaw_field,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem affineGroupEnd_kernel {Ω : Type} [Field Ω] [Algebra K Ω]
    (r : productPoints A T K) (t : productPoints A T Ω)
    (h : ∀ f : ProductEnd A T, f.points K r = 0 → f.points Ω t = 0)
    (u : productScheme A T ⟶ productScheme A T) (hu : affineGroupEnd u)
    (hr : productSchemePoints A T K r ≫ u = productSchemePoints A T K 0) :
    productSchemePoints A T Ω t ≫ u = productSchemePoints A T Ω 0 :=
  (ProductEnd.kernel_iff r t).mp h u hu.onFields hr

end
end Q484.Mixed
