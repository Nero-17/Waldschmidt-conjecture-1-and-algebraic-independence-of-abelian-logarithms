import JMapSevenN7GenericHyperplaneBaseChange
import JMapSevenN7GenericEvaluationAgreement
import JMapSevenN7TensorGeometricPoint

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

private theorem n7OriginalSpecPoint {T S L : Type} [CommRing T] [CommRing S] [CommRing L]
    {W X : Scheme.{0}} (θ : T ≃+* S) (chart : Spec (.of S) ≅ W) (w : W ⟶ X)
    (g : T →+* L) (ψ : S →+* L) (h : g = ψ.comp θ.toRingHom) :
    Spec.map (CommRingCat.ofHom g) ≫ (n7GenericSpecIso θ ≪≫ chart).hom ≫ w =
      Spec.map (CommRingCat.ofHom ψ) ≫ chart.hom ≫ w := by
  have ring : g.comp θ.symm.toRingHom = ψ := by
    subst g
    apply RingHom.ext
    intro s
    change ψ (θ (θ.symm s)) = ψ s
    rw [θ.apply_symm_apply]
  have spec : Spec.map (CommRingCat.ofHom g) ≫ (n7GenericSpecIso θ).hom =
      Spec.map (CommRingCat.ofHom ψ) := by
    change Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom θ.symm.toRingHom) = _
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,ring]
  rw [Iso.trans_hom,Category.assoc,← Category.assoc (Spec.map (CommRingCat.ofHom g))
    (n7GenericSpecIso θ).hom,spec]

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

theorem n7GenericOriginalPoint {K : Type} [Field K] [Algebra K L]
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
    let mk := Ideal.Quotient.mk C
    let R := MvPolynomial I O ⧸ C
    let t := mk (MvPolynomial.C π)
    let T := Localization.Away t
    let loc := algebraMap R T
    let H := JPGeoSatIdeal t (Ideal.span (Set.range (fun _ : Unit => mk (MvPolynomial.X i))))
    let H' := H.map loc
    let D := Ideal.span ({d i} : Set B)
    let q := p₂ ∣_ V
    let u := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk H'))
    let z := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk D)) ≫ hV.isoSpec.inv
    ∃ (β : Spec (.of T) ≅ W.toScheme)
      (arrow : Spec (.of (T ⧸ H')) ⟶ Spec (.of (B ⧸ D))),
      IsClosedImmersion u ∧ IsClosedImmersion (u ≫ β.hom) ∧ IsClosedImmersion z ∧
      (u ≫ β.hom) ≫ q = arrow ≫ z ∧ IsPullback (u ≫ β.hom) arrow q z ∧
      ∀ (P : A.pointsOver L) (hj : inChart (P.toMul.left ≫ f) j)
        (a : I → valuationSubring p L),
        (∀ k, (a k : L) = affineCoord (P.toMul.left ≫ f) j hj k) →
        ∀ G : R →+* valuationSubring p L,
          G.comp mk = n7_chart_map (n7_integer_map M) a →
          ∃! g : T →+* L, g.comp loc = (valuationSubring p L).subtype.comp G ∧
            (∀ g' : T →+* L, g'.comp loc = (valuationSubring p L).subtype.comp G → g' = g) ∧
            let point := Spec.map (CommRingCat.ofHom g) ≫ β.hom ≫ W.ι
            point ≫ p₁ = fieldSpecMap ↥M L ∧ point ≫ p₂ = P.toMul.left := by
  intro O V d pts C B S y hV p₁ p₂ W mk R t T loc H H' D q u z
  obtain ⟨θ,e,chart,v,hpoly,_,_,_,leg₁,leg₂,_,_,_,hu,hβ,hz,_,comm,pb⟩ :=
    n7GenericHyperplaneBaseChange M π hirr A f hproj j i
  let β := n7GenericSpecIso θ ≪≫ chart
  let arrow := (n7GenericSpecIso e).hom ≫ Spec.map v
  refine ⟨β,arrow,hu,hβ,hz,comm,pb,?_⟩
  intro P hj a ha G hG
  obtain ⟨g,⟨extendsG,unique,compatible⟩,_⟩ :=
    n7GenericEvaluationAgreement M π hirr C a G hG
  obtain ⟨⟨ψ,hψ,_⟩,_,legs⟩ := n7TensorGeometricPoint ↥M L A f hproj j P hj
  have eval : ∀ k, ψ (y k) = (a k : L) := fun k => (hψ k).trans (ha k).symm
  have eq : g = ψ.toRingHom.comp θ.toRingHom := compatible S y θ hpoly ψ eval
  refine ⟨g,⟨extendsG,unique,?_⟩,fun g' hg' => unique g' hg'.1⟩
  intro point
  have same : point = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ chart.hom ≫ W.ι :=
    n7OriginalSpecPoint θ chart W.ι g ψ.toRingHom eq
  rw [same]
  exact (legs ψ hψ).2 chart ⟨leg₁,leg₂⟩

#print axioms n7GenericOriginalPoint
end
end Q484.PackSeven
