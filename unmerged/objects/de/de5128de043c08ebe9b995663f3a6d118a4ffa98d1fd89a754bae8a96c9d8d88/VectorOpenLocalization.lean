import Q484.HeightFull.VectorOpenSquare
open CategoryTheory AlgebraicGeometry Q484.Geometry
set_option backward.isDefEq.respectTransparency false
namespace Q484.HeightFull
theorem vectorOpenLoc {X Y : Scheme.{0}} [IsAffine Y] (j : X ⟶ Y) [IsOpenImmersion j]
    (s : Γ(Y,⊤)) (e : Y.basicOpen s = j ''ᵁ ⊤) :
    letI := j.appTop.hom.toAlgebra
    IsLocalization.Away s Γ(X,⊤) := by
  letI := j.appTop.hom.toAlgebra
  have h := (isAffineOpen_top Y).isLocalization_basicOpen s
  have hh : ∀ (W : Y.Opens), Y.basicOpen s = W →
      letI := (Y.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op).hom.toAlgebra
      IsLocalization.Away s Γ(Y,W) := by
    rintro _ rfl
    exact h
  letI := (Y.presheaf.map (homOfLE (show j ''ᵁ ⊤ ≤ ⊤ from le_top)).op).hom.toAlgebra
  haveI := hh _ e
  let r := (j.appIso ⊤).commRingCatIsoToRingEquiv
  have eq : ∀ a : Γ(Y,⊤), r (algebraMap Γ(Y,⊤) Γ(Y,j ''ᵁ ⊤) a) = j.appTop a := by
    intro a
    change (j.appIso ⊤).hom (Y.presheaf.map (homOfLE le_top).op a) = _
    rw [j.appIso_hom']
    have m := j.map_appLE (j.preimage_image_eq ⊤).ge (homOfLE le_top).op
    have ht : j.appLE ⊤ ⊤ (by simp) = j.appTop := Scheme.Hom.appLE_eq_app j (U := ⊤)
    rw [ht] at m
    exact ConcreteCategory.congr_hom m a
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers s)
    (show Γ(Y,j ''ᵁ ⊤) ≃ₐ[Γ(Y,⊤)] Γ(X,⊤) from { r with commutes' := eq })

theorem vectorOpenLocalization {K : Type} [Field K] (A : AbelianVariety K)
    (U V : A.variety.left.Opens) (hv : IsAffineOpen V)
    (s : Γ((vectorOpen A V).left,⊤)) (e : V.toScheme.basicOpen s = V.ι ⁻¹ᵁ U) :
    letI := (vectorOpenLE A (inf_le_right (a := U) (b := V))).left.appTop.hom.toAlgebra
    IsLocalization.Away s Γ((vectorOpen A (U ⊓ V)).left,⊤) := by
  haveI : IsAffine V.toScheme := hv
  apply vectorOpenLoc (A.variety.left.homOfLE (inf_le_right (a := U) (b := V))) s
  rw [e]
  ext x
  constructor
  · intro hx
    let y : (U ⊓ V).toScheme := ⟨x.val,hx,x.property⟩
    refine ⟨y,trivial,?_⟩
    apply V.ι.isOpenEmbedding.injective
    exact congrArg (fun f : (U ⊓ V).toScheme ⟶ A.variety.left => f y)
      (Scheme.homOfLE_ι A.variety.left (inf_le_right (a := U) (b := V)))
  · rintro ⟨y,_,rfl⟩
    change (A.variety.left.homOfLE (inf_le_right (a := U) (b := V)) ≫ V.ι) y ∈ U
    rw [Scheme.homOfLE_ι]
    exact y.property.1
#print axioms vectorOpenLocalization
end Q484.HeightFull





