import Q484.HeightFull.ActionPairs

namespace Q484.Height
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open Q484.HeightFull WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj

variable {I K L : Type} [Fintype I] [Field K] [DecidableEq K] [Field L] [Algebra K L] [DecidableEq L]
    {B G : Over (Spec (.of K))} [GrpObj B] [IsCommMonObj B] [GrpObj G] [IsCommMonObj G]

theorem rankChosenGround (W : WeierstrassCurve.Affine K)
    (u₀ : G ⟶ ∏ᶜ fun _ : I => B) [∀ i, IsMonHom (u₀ ≫ Pi.π (fun _ : I => B) i)]
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (φ₀ : schemePoints B (Over.mk (𝟙 (Spec (.of K)))) →+ W.Point)
    (compat : ∀ x, weierstrassBasePoint W L (φ₀ x) = identify (restrictPoints B (fieldPointArrow K L) x))
    (points : I → W.Point) (R₀ : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (projStar : (fun k => identify (mapFieldPoints (u₀ ≫ Pi.π (fun _ : I => B) k)
      (restrictPoints G (fieldPointArrow K L) R₀))) = fun j => weierstrassBasePoint W L (points j)) :
    ∀ i, φ₀ (markedGroundMap (u₀ ≫ Pi.π (fun _ : I => B) i) R₀) = points i := by
  have inj : Function.Injective (weierstrassBasePoint W L) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    cases x with
    | zero => rfl
    | some _ _ _ => cases h
  intro i
  apply inj
  rw [compat,markedOrbitNatural]
  exact congrFun projStar i

#print axioms rankChosenGround
end Q484.Height

