import JMapSevenN7GenericSchemeSquare
import JMapSevenN7TensorHyperplanePullback
import N7TensorBaseChangeOpen

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.PackSeven
noncomputable section
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

private theorem n7ChangeCorner {A B W V Z : Scheme.{0}} (e : A ≅ B)
    (r : B ⟶ W) (u : A ⟶ W) (v : B ⟶ Z) (q : W ⟶ V) (z : Z ⟶ V)
    (comm : e.hom ≫ r = u) (pb : IsPullback r v q z) :
    IsPullback u (e.hom ≫ v) q z := by
  subst u
  refine pb.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  all_goals simp

def N7ChangeTensorData {F I S B : Type} [Field F] [CommRing S] [Algebra F S] [CommRing B]
    {W U₀ X V : Scheme.{0}} (w : W ⟶ U₀) (p₁ : U₀ ⟶ Spec (.of F)) (p₂ : U₀ ⟶ X)
    (inc : B →+* S) (base : Spec (.of B) ⟶ X) (iv : Spec (.of B) ⟶ V) (q : W ⟶ V)
    (y : I → S) (d : I → B) (i : I) : Prop :=
    let D := Ideal.span ({d i} : Set B)
    let J := Ideal.span ({y i} : Set S)
    let r := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
    let z := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk D)) ≫ iv
    IsClosedImmersion z ∧
    ∀ chart : Spec (.of S) ≅ W,
      chart.hom ≫ w ≫ p₁ = Spec.map (CommRingCat.ofHom (algebraMap F S)) →
      chart.hom ≫ w ≫ p₂ = Spec.map (CommRingCat.ofHom inc) ≫ base →
      (chart.hom ≫ q = Spec.map (CommRingCat.ofHom inc) ≫ iv) ∧
      ∃ v : CommRingCat.of (B ⧸ D) ⟶ CommRingCat.of (S ⧸ J),
        IsPullback (r ≫ chart.hom) (Spec.map v) q z

def N7ChangeRing {F I S B : Type} [Field F] [CommRing S] [Algebra F S] [CommRing B]
    {W U₀ X V : Scheme.{0}} (w : W ⟶ U₀) (p₁ : U₀ ⟶ Spec (.of F)) (p₂ : U₀ ⟶ X)
    (inc : B →+* S) (base : Spec (.of B) ⟶ X) (iv : Spec (.of B) ⟶ V) (q : W ⟶ V)
    {P R T : Type} [CommRing R] [CommRing T]
    (m : R →+* T) (mk : P → R) (x : I → R) (H : Ideal T)
    (E : P → S) (y : I → S) (d : I → B) (i : I) : Prop :=
    let D := Ideal.span ({d i} : Set B)
    let J := Ideal.span ({y i} : Set S)
    let u := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk H))
    let r := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
    let z := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk D)) ≫ iv
    ∃ (θ : T ≃+* S) (e : (T ⧸ H) ≃+* (S ⧸ J)) (chart : Spec (.of S) ≅ W)
      (v : CommRingCat.of (B ⧸ D) ⟶ CommRingCat.of (S ⧸ J)),
      let β := n7GenericSpecIso θ ≪≫ chart
      let β₀ := n7GenericSpecIso e
      let arrow := β₀.hom ≫ Spec.map v
      (∀ b, θ (m (mk b)) = E b) ∧
      (∀ k, θ (m (x k)) = y k) ∧
      H.map θ.toRingHom = J ∧
      (∀ x, e (Ideal.Quotient.mk H x) = Ideal.Quotient.mk J (θ x)) ∧
      chart.hom ≫ w ≫ p₁ = Spec.map (CommRingCat.ofHom (algebraMap F S)) ∧
      chart.hom ≫ w ≫ p₂ = Spec.map (CommRingCat.ofHom inc) ≫ base ∧
      chart.hom ≫ q = Spec.map (CommRingCat.ofHom inc) ≫ iv ∧
      β.hom ≫ w ≫ p₁ =
        Spec.map (CommRingCat.ofHom (θ.symm.toRingHom.comp (algebraMap F S))) ∧
      β.hom ≫ w ≫ p₂ =
        Spec.map (CommRingCat.ofHom (θ.symm.toRingHom.comp inc)) ≫ base ∧
      IsClosedImmersion u ∧ IsClosedImmersion (u ≫ β.hom) ∧ IsClosedImmersion z ∧
      β₀.hom ≫ r ≫ chart.hom = u ≫ β.hom ∧
      (u ≫ β.hom) ≫ q = arrow ≫ z ∧
      IsPullback (u ≫ β.hom) arrow q z

def N7ChangeAway {F I S B : Type} [Field F] [CommRing S] [Algebra F S] [CommRing B]
    {W U₀ X V : Scheme.{0}} (w : W ⟶ U₀) (p₁ : U₀ ⟶ Spec (.of F)) (p₂ : U₀ ⟶ X)
    (inc : B →+* S) (base : Spec (.of B) ⟶ X) (iv : Spec (.of B) ⟶ V) (q : W ⟶ V)
    {O : Type} [CommRing O] [Algebra O F]
    (π : O) (C : Ideal (MvPolynomial I O)) (y : I → S) (d : I → B) (i : I) : Prop :=
  let mk := Ideal.Quotient.mk C
  let m := algebraMap (MvPolynomial I O ⧸ C) (Localization.Away (mk (MvPolynomial.C π)))
  let H := JPGeoSatIdeal (mk (MvPolynomial.C π))
    (Ideal.span (Set.range (fun _ : Unit => mk (MvPolynomial.X i))))
  N7ChangeRing w p₁ p₂ inc base iv q m mk (fun k => mk (MvPolynomial.X k)) (H.map m)
    (fun b => MvPolynomial.aeval (R := F) y (MvPolynomial.map (algebraMap O F) b)) y d i

private theorem n7ChangeRingJoin {F I S B : Type} [Field F] [CommRing S] [Algebra F S] [CommRing B]
    {W U₀ X V : Scheme.{0}} (w : W ⟶ U₀) (p₁ : U₀ ⟶ Spec (.of F)) (p₂ : U₀ ⟶ X)
    (inc : B →+* S) (base : Spec (.of B) ⟶ X) (iv : Spec (.of B) ⟶ V) (q : W ⟶ V)
    {P R T : Type} [CommRing R] [CommRing T]
    (m : R →+* T) (mk : P → R) (x : I → R) (H : Ideal T)
    (E : P → S) (y : I → S) (d : I → B) (i : I)
    (sq : N7SchemeRingSquare w p₁ p₂ inc base m mk x H E y i)
    (tensor : N7ChangeTensorData w p₁ p₂ inc base iv q y d i) :
    N7ChangeRing w p₁ p₂ inc base iv q m mk x H E y d i := by
  unfold N7ChangeRing
  intro D J u r z
  obtain ⟨θ,e,chart,hpoly,hx,hideal,he,h₁,h₂,b₁,b₂,hu,_,_,comm,_⟩ := sq
  obtain ⟨closed,allCharts⟩ := tensor
  obtain ⟨leg,v,pb⟩ := allCharts chart h₁ h₂
  let β := n7GenericSpecIso θ ≪≫ chart
  let β₀ := n7GenericSpecIso e
  haveI : IsClosedImmersion u := hu
  have square := n7ChangeCorner β₀ (r ≫ chart.hom) (u ≫ β.hom) (Spec.map v)
    q z comm pb
  exact ⟨θ,e,chart,v,hpoly,hx,hideal,he,h₁,h₂,leg,
    b₁,b₂,hu,inferInstance,closed,comm,square.w,square⟩

private theorem n7ChangeAwayJoin {F I S B : Type} [Field F] [CommRing S] [Algebra F S] [CommRing B]
    {W U₀ X V : Scheme.{0}} (w : W ⟶ U₀) (p₁ : U₀ ⟶ Spec (.of F)) (p₂ : U₀ ⟶ X)
    (inc : B →+* S) (base : Spec (.of B) ⟶ X) (iv : Spec (.of B) ⟶ V) (q : W ⟶ V)
    {O : Type} [CommRing O] [Algebra O F]
    (π : O) (C : Ideal (MvPolynomial I O)) (y : I → S) (d : I → B) (i : I)
    (sq : N7SchemeAwaySquare w p₁ p₂ inc base π C y i)
    (tensor : N7ChangeTensorData w p₁ p₂ inc base iv q y d i) :
    N7ChangeAway w p₁ p₂ inc base iv q π C y d i := by
  let mk := Ideal.Quotient.mk C
  let m := algebraMap (MvPolynomial I O ⧸ C) (Localization.Away (mk (MvPolynomial.C π)))
  let H := JPGeoSatIdeal (mk (MvPolynomial.C π))
    (Ideal.span (Set.range (fun _ : Unit => mk (MvPolynomial.X i))))
  exact n7ChangeRingJoin w p₁ p₂ inc base iv q m mk (fun k => mk (MvPolynomial.X k)) (H.map m)
    (fun b => MvPolynomial.aeval (R := F) y (MvPolynomial.map (algebraMap O F) b)) y d i sq tensor

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

theorem n7GenericHyperplaneBaseChange {K : Type} [Field K] [Algebra K L]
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
    N7ChangeAway (F := ↥M) (S := S) (O := ↥O) W.ι p₁ p₂ inc.toRingHom
      hV.fromSpec hV.isoSpec.inv (p₂ ∣_ V) π C y d i := by
  intro O V d pts C B S y hV p₁ p₂ W inc
  refine n7ChangeAwayJoin (F := ↥M) (S := S) (O := ↥O) W.ι p₁ p₂ inc.toRingHom
    hV.fromSpec hV.isoSpec.inv (p₂ ∣_ V) π C y d i
    (n7GenericSchemeSquare M π hirr A f hproj j i) ?_
  obtain ⟨closed,other,g₁,g₂,_,v,_,pb⟩ := n7TensorHyperplanePullback ↥M A f hproj j i
  obtain ⟨unique,coords⟩ := n7TensorOpenCoordinates ↥M A f hproj j
  unfold N7ChangeTensorData
  intro D J r z
  refine ⟨closed,?_⟩
  intro chart h₁ h₂
  have same : other = chart := unique.unique ⟨g₁,g₂⟩ ⟨h₁,h₂⟩
  subst other
  exact ⟨(coords chart h₁ h₂).1,v,pb⟩

#print axioms n7GenericHyperplaneBaseChange
end
end Q484.PackSeven
