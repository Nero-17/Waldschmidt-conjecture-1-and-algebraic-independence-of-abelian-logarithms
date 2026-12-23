import JMapSevenN6ChartDeltaOpen

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MvPolynomial Q484.Geometry
open scoped TensorProduct
namespace Q484.Projection
open ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

theorem n6_localized_spec_over {F : Type} [Field F] {X : Scheme.{0}}
    {V : X.Opens} (hV : IsAffineOpen V) (π : X ⟶ Spec (.of F))
    [Algebra F Γ(X,V)]
    (hc : hV.isoSpec.inv ≫ V.ι ≫ π =
      Spec.map (CommRingCat.ofHom (algebraMap F Γ(X,V))))
    (δ : Γ(X,V)) :
    ∃ e : (X.basicOpen δ).toScheme ≅ Spec (.of (Localization.Away δ)),
      e.inv ≫ (X.basicOpen δ).ι ≫ π =
        Spec.map (CommRingCat.ofHom (algebraMap F (Localization.Away δ))) := by
  letI := hV.isLocalization_basicOpen δ
  let l := IsLocalization.algEquiv (.powers δ) Γ(X,X.basicOpen δ) (Localization.Away δ)
  let hD := hV.basicOpen δ
  refine ⟨hD.isoSpec ≪≫ Scheme.Spec.mapIso l.toRingEquiv.toCommRingCatIso.symm.op,?_⟩
  let r := X.presheaf.map (homOfLE (X.basicOpen_le δ)).op
  have hr : r ≫ l.toRingEquiv.toCommRingCatIso.hom =
      CommRingCat.ofHom (algebraMap Γ(X,V) (Localization.Away δ)) := by
    ext x
    exact l.commutes x
  change (Spec.map l.toRingEquiv.toCommRingCatIso.hom ≫ hD.isoSpec.inv) ≫
    (X.basicOpen δ).ι ≫ π = _
  rw [Category.assoc, ← Category.assoc hD.isoSpec.inv]
  change Spec.map _ ≫ hD.fromSpec ≫ π = _
  rw [← hV.map_fromSpec hD (homOfLE (X.basicOpen_le δ)).op, Category.assoc]
  change Spec.map _ ≫ Spec.map r ≫ (hV.isoSpec.inv ≫ V.ι) ≫ π = _
  rw [Category.assoc hV.isoSpec.inv, hc, ← Category.assoc, ← Spec.map_comp, hr,
    ← Spec.map_comp]
  congr 1

theorem n6_conjugate_spec {F B σ : Type} [Field F] [CommRing B] [Algebra F B]
    (δ : B) (v : σ → Localization.Away δ)
    (hv : Function.Surjective (aeval (R := F) v))
    (L : Type) [Field L] [Algebra F L] :
    Nonempty (pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))
      (Spec.map (CommRingCat.ofHom (algebraMap F (Localization.Away δ)))) ≅
      Spec (.of (L ⊗[F] Localization.Away δ))) ∧
    Function.Surjective (aeval (R := L)
      (fun j => (1 ⊗ₜ[F] v j : L ⊗[F] Localization.Away δ))) :=
  ⟨⟨pullbackSpecIso F L (Localization.Away δ)⟩,n6_delta_generators δ v hv L⟩

theorem n6_chart_same_cut {F ι : Type} [Field F] (A : AbelianVariety F)
    (e : A.variety.left ⟶ space ι F) [IsClosedImmersion e]
    (he : e ≫ projection ι F = A.variety.hom) (i : ι)
    (δ : Γ(A.variety.left, e ⁻¹ᵁ U F i)) (hne : δ ≠ 0) :
    ∃ (d : ℕ) (g : MvPolynomial ι F), (X i * g).IsHomogeneous (d+1) ∧
      e ⁻¹ᵁ Proj.basicOpen (grading ι F) (X i * g) = A.variety.left.basicOpen δ ∧
      (∃ f : A.variety.left ⟶ space (Veronese.Coord ι) F, IsClosedImmersion f ∧
        f ≫ projection (Veronese.Coord ι) F = A.variety.hom ∧
        f ⁻¹ᵁ U F none = A.variety.left.basicOpen δ) ∧
      ∀ (Y : Scheme.{0}) (u : Y ⟶ A.variety.left) [Flat u],
        Dense (u ⁻¹ᵁ e ⁻¹ᵁ Proj.basicOpen (grading ι F) (X i * g) : Set Y) := by
  obtain ⟨⟨d,g,hg,hcut,hf⟩,_,_,hd⟩ := n6_delta_open A e he i δ hne
  refine ⟨d,g,?_,hcut,hf,?_⟩
  · rw [Nat.add_comm]
    exact (isHomogeneous_X F i).mul hg
  · rw [hcut]
    exact hd
end Q484.Projection
