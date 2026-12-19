import Q484.HeightFull.VectorOpenLocalization

open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false

theorem n7ClearOpen25 {X : Scheme.{0}} (U V : X.Opens) [IsAffine V.toScheme]
    (u : Γ(V.toScheme,⊤)) (e : V.toScheme.basicOpen u = V.ι ⁻¹ᵁ U) :
    let b := X.homOfLE (inf_le_right (a := U) (b := V))
    letI := b.appTop.hom.toAlgebra
    IsLocalization.Away u Γ((U ⊓ V).toScheme,⊤) := by
  apply vectorOpenLoc (X.homOfLE (inf_le_right (a := U) (b := V))) u
  rw [e]
  ext x
  constructor
  · intro hx
    let y : (U ⊓ V).toScheme := ⟨x.val,hx,x.property⟩
    refine ⟨y,trivial,?_⟩
    apply V.ι.isOpenEmbedding.injective
    exact congrArg (fun f : (U ⊓ V).toScheme ⟶ X => f y)
      (Scheme.homOfLE_ι X (inf_le_right (a := U) (b := V)))
  · rintro ⟨y,_,rfl⟩
    change (X.homOfLE (inf_le_right (a := U) (b := V)) ≫ V.ι) y ∈ U
    rw [Scheme.homOfLE_ι]
    exact y.property.1

theorem n7ClearOpenWitness25 {X : Scheme.{0}} (U V : X.Opens) [IsAffine V.toScheme]
    {F : Type} [Field F] (j : Γ((U ⊓ V).toScheme,⊤) →+* F) (s : F)
    (u : Γ(V.toScheme,⊤)) (e : V.toScheme.basicOpen u = V.ι ⁻¹ᵁ U)
    (hu : j ((X.homOfLE (inf_le_right (a := U) (b := V))).appTop u) = s) :
    let b := X.homOfLE (inf_le_right (a := U) (b := V))
    ∃ (_ : Algebra Γ(V.toScheme,⊤) Γ((U ⊓ V).toScheme,⊤)) (v : Γ(V.toScheme,⊤)),
      IsLocalization.Away v Γ((U ⊓ V).toScheme,⊤) ∧
      (∀ f, algebraMap Γ(V.toScheme,⊤) Γ((U ⊓ V).toScheme,⊤) f = b.appTop f) ∧
      j (b.appTop v) = s := by
  exact ⟨(X.homOfLE (inf_le_right (a := U) (b := V))).appTop.hom.toAlgebra,
    u,n7ClearOpen25 U V u e,fun _ => rfl,hu⟩

#print axioms n7ClearOpenWitness25
end Q484.HeightFull
