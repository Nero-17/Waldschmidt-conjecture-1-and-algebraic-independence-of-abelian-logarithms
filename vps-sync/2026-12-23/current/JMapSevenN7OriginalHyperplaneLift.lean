import JMapSevenN7GenericOriginalPoint
import JMapSevenN7FullChartFlat
import JMapSevenN7IntegralGenericLift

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

private theorem n7OriginalLiftSquare {X T W H Z V : Scheme.{0}}
    (β : T ≅ W) (u : H ⟶ T) (arrow : H ⟶ Z) (q : W ⟶ V) (z : Z ⟶ V)
    [Mono u] [Mono z] (pb : IsPullback (u ≫ β.hom) arrow q z) (x : X ⟶ T) :
    ((∃! a : X ⟶ H, a ≫ u = x) ↔ ∃! y : X ⟶ Z, y ≫ z = (x ≫ β.hom) ≫ q) ∧
    ∀ y : X ⟶ Z, y ≫ z = (x ≫ β.hom) ≫ q →
      ∃! a : X ⟶ H, a ≫ u = x ∧ a ≫ arrow = y := by
  have lift : ∀ y : X ⟶ Z, y ≫ z = (x ≫ β.hom) ≫ q →
      ∃! a : X ⟶ H, a ≫ u = x ∧ a ≫ arrow = y := by
    intro y hy
    let a := pb.lift (x ≫ β.hom) y hy.symm
    have ha : a ≫ u = x := by
      apply (cancel_mono β.hom).mp
      rw [Category.assoc]
      exact pb.lift_fst _ _ hy.symm
    exact ⟨a,⟨ha,pb.lift_snd _ _ hy.symm⟩,fun b hb =>
      (cancel_mono u).mp (hb.1.trans ha.symm)⟩
  refine ⟨⟨?_,?_⟩,lift⟩
  · rintro ⟨a,ha,_⟩
    have eq : (a ≫ arrow) ≫ z = (x ≫ β.hom) ≫ q := by
      rw [Category.assoc,← pb.w,← Category.assoc,← Category.assoc,ha]
    exact ⟨a ≫ arrow,eq,fun y hy => (cancel_mono z).mp (hy.trans eq.symm)⟩
  · rintro ⟨y,hy,_⟩
    obtain ⟨a,⟨ha,_⟩,_⟩ := lift y hy
    exact ⟨a,ha,fun b hb => (cancel_mono u).mp (hb.trans ha.symm)⟩

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

theorem n7OriginalHyperplaneLift {K : Type} [Field K] [Algebra K L]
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
            let x := Spec.map (CommRingCat.ofHom g)
            let point := x ≫ β.hom ≫ W.ι
            point ≫ p₁ = fieldSpecMap ↥M L ∧ point ≫ p₂ = P.toMul.left ∧
            (N7SchemeLift H G (n7_integer_map M) ↔ G (mk (MvPolynomial.X i)) = 0) ∧
            (G (mk (MvPolynomial.X i)) = 0 ↔ ¬ inChart (P.toMul.left ≫ f) i) ∧
            (¬ inChart (P.toMul.left ≫ f) i ↔
              ∃! y : Spec (.of L) ⟶ Spec (.of (B ⧸ D)), y ≫ z = (x ≫ β.hom) ≫ q) ∧
            (G (mk (MvPolynomial.X i)) = 0 ↔
              ∃! b : Spec (.of L) ⟶ Spec (.of (T ⧸ H')), b ≫ u = x) ∧
            ∀ y : Spec (.of L) ⟶ Spec (.of (B ⧸ D)), y ≫ z = (x ≫ β.hom) ≫ q →
              ∃! b : Spec (.of L) ⟶ Spec (.of (T ⧸ H')), b ≫ u = x ∧ b ≫ arrow = y := by
  intro O V d pts C B hV p₁ p₂ W mk R t T loc H H' D q u z
  obtain ⟨β,arrow,hu,hβ,hz,comm,pb,points⟩ := n7GenericOriginalPoint M π hirr A f hproj j i
  letI : IsClosedImmersion u := hu
  letI : IsClosedImmersion z := hz
  have maps : H' = Ideal.map loc (Ideal.span (Set.range (fun _ : Unit => mk (MvPolynomial.X i)))) :=
    (n7FullChartFlat M π hirr A f hproj j i).2.2.1
  refine ⟨β,arrow,hu,hβ,hz,comm,pb,?_⟩
  intro P hj a ha G hG
  obtain ⟨g,⟨hg,unique,h₁,h₂⟩,_⟩ := points P hj a ha G hG
  have base : G.comp (algebraMap ↥O R) = n7_integer_map M := by
    apply RingHom.ext
    intro b
    have ev := DFunLike.congr_fun hG (MvPolynomial.C b)
    exact ev.trans (show n7_chart_map (n7_integer_map M) a (MvPolynomial.C b) =
      n7_integer_map M b by simp [n7_chart_map])
  have evX : G (mk (MvPolynomial.X i)) = a i :=
    (DFunLike.congr_fun hG (MvPolynomial.X i)).trans (by simp [n7_chart_map])
  have zero : G (mk (MvPolynomial.X i)) = 0 ↔ ¬ inChart (P.toMul.left ≫ f) i := by
    rw [evX,← affineCoord_ne (P.toMul.left ≫ f) j hj i,← ha i]
    simp only [ne_eq,not_not]
    exact ⟨fun h => congrArg (fun b : valuationSubring p L => (b : L)) h,fun h => Subtype.ext h⟩
  obtain ⟨_,scheme,generic,_,_⟩ := n7IntegralGenericLift (O := ↥O) (R := R) π
    (mk (MvPolynomial.X i)) (n7_integer_map M) (valuationSubring p L).subtype
    (fun _ _ h => Subtype.ext h) G base maps g hg
  refine ⟨g,⟨hg,unique,?_⟩,fun g' hg' => unique g' hg'.1⟩
  intro x point
  have compat := n7OriginalLiftSquare β u arrow q z pb x
  exact ⟨h₁,h₂,scheme,zero,zero.symm.trans (generic.trans compat.1),generic,compat.2⟩

#print axioms n7OriginalHyperplaneLift
end
end Q484.PackSeven
