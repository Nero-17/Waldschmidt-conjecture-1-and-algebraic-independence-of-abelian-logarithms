import Q484.Main.CommonChart

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ChartPhysical
open Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart MvPolynomial
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The original coordinate presentation, retained before the marked point is chosen. -/
inductive SourcePresentation {K : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) : ∀ (Z : E.total.left.Opens) {ρ : Type} [Fintype ρ],
      (ρ → Γ(E.total.left,Z)) → Prop where
  | chart {r : ℕ} (emb : A.variety.left ⟶ space (Fin r) K) [closed : IsClosedImmersion emb]
      (i : Fin r) (he : emb ≫ projection (Fin r) K = A.variety.hom)
      (hi : pointSupport A.variety A.origin ∈ emb ⁻¹ᵁ U K i)
      (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i))
      (hq : ∀ a, q a = emb.app (U K i) (chartEquiv K i a))
      (s : (emb ⁻¹ᵁ U K i).toScheme ⟶ E.total.left)
      (hs : s ≫ E.projection.left = (emb ⁻¹ᵁ U K i).ι)
      {a b : ℕ} (δ : Γ(A.variety.left, emb ⁻¹ᵁ U K i))
      (p : Fin a → Γ(A.variety.left, emb ⁻¹ᵁ U K i))
      (w : Fin b → Γ(A.variety.left, emb ⁻¹ᵁ U K i))
      (hb : SectionBounds K (fun k => q (X k)) p w δ) :
      SourcePresentation E (E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ)
        (totalCoords E ((affine_U K i).preimage emb) δ s hs (localizedFamily δ p w))

end Q484.ChartPhysical
