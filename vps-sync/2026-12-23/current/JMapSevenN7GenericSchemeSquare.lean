import JMapSevenN7GenericChartHyperplane
import JMapSevenN7TensorBaseChangeOpen

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.PackSeven
noncomputable section
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

def n7GenericSpecIso {T S : Type} [CommRing T] [CommRing S] (θ : T ≃+* S) :
    Spec (.of T) ≅ Spec (.of S) :=
  Scheme.Spec.mapIso θ.toCommRingCatIso.symm.op

theorem n7GenericQuotientSquare {T S : Type} [CommRing T] [CommRing S]
    (H : Ideal T) (J : Ideal S) (θ : T ≃+* S) (e : (T ⧸ H) ≃+* (S ⧸ J))
    (he : ∀ x, e (Ideal.Quotient.mk H x) = Ideal.Quotient.mk J (θ x))
    {W : Scheme.{0}} (chartIso : Spec (.of S) ≅ W) :
    let u := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk H))
    let v := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
    let β := n7GenericSpecIso θ ≪≫ chartIso
    let β₀ := n7GenericSpecIso e
    IsClosedImmersion u ∧ IsClosedImmersion v ∧ IsClosedImmersion (v ≫ chartIso.hom) ∧
    β₀.hom ≫ v ≫ chartIso.hom = u ≫ β.hom ∧ IsPullback β₀.hom u (v ≫ chartIso.hom) β.hom := by
  intro u v β β₀
  have eq : e.symm.toRingHom.comp (Ideal.Quotient.mk J) =
      (Ideal.Quotient.mk H).comp θ.symm.toRingHom := by
    apply RingHom.ext
    intro x
    change e.symm (Ideal.Quotient.mk J x) = Ideal.Quotient.mk H (θ.symm x)
    apply e.injective
    rw [e.apply_symm_apply,he,θ.apply_symm_apply]
  have comm : β₀.hom ≫ v = u ≫ (n7GenericSpecIso θ).hom := by
    change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk H)) ≫
        Spec.map (CommRingCat.ofHom θ.symm.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp,eq]
  have sq : β₀.hom ≫ v ≫ chartIso.hom = u ≫ β.hom := by
    rw [← Category.assoc,comm,Category.assoc] <;> rfl
  haveI hu : IsClosedImmersion u :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Ideal.Quotient.mk H)) Ideal.Quotient.mk_surjective
  haveI hv : IsClosedImmersion v :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Ideal.Quotient.mk J)) Ideal.Quotient.mk_surjective
  exact ⟨hu,hv,inferInstance,sq,IsPullback.of_horiz_isIso ⟨sq⟩⟩

def N7SchemeRingSquare {F I S B : Type} [Field F] [CommRing S] [Algebra F S] [CommRing B]
    {W D X : Scheme.{0}} (w : W ⟶ D) (p₁ : D ⟶ Spec (.of F)) (p₂ : D ⟶ X)
    (inc : B →+* S) (base : Spec (.of B) ⟶ X)
    {P R T : Type} [CommRing R] [CommRing T]
    (m : R →+* T) (mk : P → R) (z : I → R) (H : Ideal T)
    (E : P → S) (y : I → S) (i : I) : Prop :=
    let J := Ideal.span {y i}
    let u := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk H))
    let v := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
    ∃ (θ : T ≃+* S) (e : (T ⧸ H) ≃+* (S ⧸ J)) (chartIso : Spec (.of S) ≅ W),
      let β := n7GenericSpecIso θ ≪≫ chartIso
      let β₀ := n7GenericSpecIso e
      (∀ q, θ (m (mk q)) = E q) ∧
      (∀ k, θ (m (z k)) = y k) ∧
      H.map θ.toRingHom = J ∧
      (∀ x, e (Ideal.Quotient.mk H x) = Ideal.Quotient.mk J (θ x)) ∧
      chartIso.hom ≫ w ≫ p₁ = Spec.map (CommRingCat.ofHom (algebraMap F S)) ∧
      chartIso.hom ≫ w ≫ p₂ = Spec.map (CommRingCat.ofHom inc) ≫ base ∧
      β.hom ≫ w ≫ p₁ =
        Spec.map (CommRingCat.ofHom (θ.symm.toRingHom.comp (algebraMap F S))) ∧
      β.hom ≫ w ≫ p₂ =
        Spec.map (CommRingCat.ofHom (θ.symm.toRingHom.comp inc)) ≫ base ∧
      IsClosedImmersion u ∧ IsClosedImmersion v ∧ IsClosedImmersion (v ≫ chartIso.hom) ∧
      β₀.hom ≫ v ≫ chartIso.hom = u ≫ β.hom ∧ IsPullback β₀.hom u (v ≫ chartIso.hom) β.hom

def N7SchemeAwaySquare {F I S B : Type} [Field F] [CommRing S] [Algebra F S] [CommRing B]
    {W D X : Scheme.{0}} (w : W ⟶ D) (p₁ : D ⟶ Spec (.of F)) (p₂ : D ⟶ X)
    (inc : B →+* S) (base : Spec (.of B) ⟶ X)
    {O : Type} [CommRing O] [Algebra O F]
    (π : O) (C : Ideal (MvPolynomial I O)) (y : I → S) (i : I) : Prop :=
    let mk := Ideal.Quotient.mk C
    let m := algebraMap (MvPolynomial I O ⧸ C) (Localization.Away (mk (MvPolynomial.C π)))
    let H := JPGeoSatIdeal (mk (MvPolynomial.C π))
      (Ideal.span (Set.range (fun _ : Unit => mk (MvPolynomial.X i))))
    N7SchemeRingSquare w p₁ p₂ inc base m mk (fun k => mk (MvPolynomial.X k)) (H.map m)
      (fun q => MvPolynomial.aeval (R := F) y (MvPolynomial.map (algebraMap O F) q)) y i

private theorem n7SchemeRingJoin {F I S B : Type} [Field F] [CommRing S] [Algebra F S] [CommRing B]
    {W D X : Scheme.{0}} (w : W ⟶ D) (p₁ : D ⟶ Spec (.of F)) (p₂ : D ⟶ X)
    (inc : B →+* S) (base : Spec (.of B) ⟶ X)
    {O P R T : Type} [CommRing R] [CommRing T]
    (m : R →+* T) (mk : P → R) (c : O → R) (z : I → R) (H : Ideal R)
    (E : P → S) (d : O → S) (y : I → S) (i : I)
    (agree : N7GenericRingAgreement m mk c z H E d y i)
    (chartIso : Spec (.of S) ≅ W)
    (h₁ : chartIso.hom ≫ w ≫ p₁ = Spec.map (CommRingCat.ofHom (algebraMap F S)))
    (h₂ : chartIso.hom ≫ w ≫ p₂ = Spec.map (CommRingCat.ofHom inc) ≫ base) :
    N7SchemeRingSquare w p₁ p₂ inc base m mk z (H.map m) E y i := by
  obtain ⟨θ,hq,hx,_,_,hH,e,he⟩ := agree
  unfold N7SchemeRingSquare
  intro J u v
  refine ⟨θ,e,chartIso,hq,hx,hH,he,h₁,h₂,?_,?_,n7GenericQuotientSquare (H.map m) J θ e he chartIso⟩
  · change ((n7GenericSpecIso θ).hom ≫ chartIso.hom) ≫ w ≫ p₁ = _
    rw [Category.assoc,h₁,CommRingCat.ofHom_comp,Spec.map_comp] <;> rfl
  · change ((n7GenericSpecIso θ).hom ≫ chartIso.hom) ≫ w ≫ p₂ = _
    rw [Category.assoc,h₂,CommRingCat.ofHom_comp,Spec.map_comp,
      Category.assoc] <;> rfl

private theorem n7SchemeAwayJoin {F I S B : Type} [Field F] [CommRing S] [Algebra F S] [CommRing B]
    {W D X : Scheme.{0}} (w : W ⟶ D) (p₁ : D ⟶ Spec (.of F)) (p₂ : D ⟶ X)
    (inc : B →+* S) (base : Spec (.of B) ⟶ X)
    {O : Type} [CommRing O] [Algebra O F]
    (π : O) (C : Ideal (MvPolynomial I O)) (y : I → S) (i : I)
    (agree : N7GenericHyperplaneAgreement (F := F) π C y i)
    (chartIso : Spec (.of S) ≅ W)
    (h₁ : chartIso.hom ≫ w ≫ p₁ = Spec.map (CommRingCat.ofHom (algebraMap F S)))
    (h₂ : chartIso.hom ≫ w ≫ p₂ = Spec.map (CommRingCat.ofHom inc) ≫ base) :
    N7SchemeAwaySquare w p₁ p₂ inc base π C y i := by
  let mk := Ideal.Quotient.mk C
  let m := algebraMap (MvPolynomial I O ⧸ C) (Localization.Away (mk (MvPolynomial.C π)))
  let H := JPGeoSatIdeal (mk (MvPolynomial.C π))
    (Ideal.span (Set.range (fun _ : Unit => mk (MvPolynomial.X i))))
  exact n7SchemeRingJoin (O := O) (F := F) w p₁ p₂ inc base m mk
    (fun a => mk (MvPolynomial.C a)) (fun k => mk (MvPolynomial.X k)) H
    (fun q => MvPolynomial.aeval (R := F) y (MvPolynomial.map (algebraMap O F) q))
    (fun a => algebraMap F S (algebraMap O F a)) y i agree chartIso h₁ h₂

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

theorem n7GenericSchemeSquare {K : Type} [Field K] [Algebra K L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hproj : f ≫ projection I K = A.variety.hom) (j i : I) :
    let O := n7_integer_ring M
    let V := f ⁻¹ᵁ U K j
    let d := fun k : I => f.app (U K j) (sectionEquiv K j (ratio K j k))
    let pts := {v : I → L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) j),
      ∀ k, v k = affineCoord (Q.toMul.left ≫ f) j h k}
    let C := n7FullChartKernel ((valuationSubring p L).subtype.comp (n7_integer_map M)) pts
    let B := Γ(A.variety.left,V)
    let S := ↥M ⊗[K] B
    let y := fun k => (1 : M) ⊗ₜ[K] d k
    let hV : IsAffineOpen V := (affine_U K j).preimage f
    let p₁ := pullback.fst (fieldSpecMap K ↥M) A.variety.hom
    let p₂ := pullback.snd (fieldSpecMap K ↥M) A.variety.hom
    let W := p₂ ⁻¹ᵁ V
    let inc : B →ₐ[K] S := Algebra.TensorProduct.includeRight
    N7SchemeAwaySquare (F := ↥M) (S := S) W.ι p₁ p₂ inc.toRingHom hV.fromSpec
      (O := ↥O) π C y i := by
  intro O V d pts C B S y hV p₁ p₂ W inc
  obtain ⟨chartIso,h₁,h₂,_⟩ := n7TensorBaseChangeOpen ↥M A f hproj j
  exact n7SchemeAwayJoin (O := ↥O) (F := ↥M) (S := S) W.ι p₁ p₂ inc.toRingHom
    hV.fromSpec π C y i (n7GenericChartHyperplane M π hirr A f hproj j i) chartIso h₁ h₂

#print axioms n7GenericQuotientSquare
#print axioms n7GenericSchemeSquare
end
end Q484.PackSeven
