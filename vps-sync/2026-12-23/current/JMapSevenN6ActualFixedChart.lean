import JMapSevenN6ActualSectionProjection
import JMapSevenN6ActualDeltaCartier
import JMapSevenN6ActualDeltaGenerators
import JMapSevenN6ActualSectionBounds
import JMapSevenN6ComplexOpenGenerators
import Q484.Geometry.AbelianTopology

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
namespace Q484.Projection
open ProjectiveChart N6Power Q484.Local
noncomputable section
open scoped Classical TensorProduct
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.weightedGradedAlgebra sectionAlgebra
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096

/-- A single projection and discriminant chart for the given section family.
The generators and degree loss are independent of the power, the section
and the complex embedding. -/
theorem n6ActualFixedChart {K I : Type} [Field K] [CharZero K] [Fintype I]
    (g : ℕ) (A : AbelianVariety K) (dim : topologicalKrullDim A.variety.left = g)
    (L : A.variety.left.Modules) (t : I → Γ(L,⊤))
    (gen : ∀ x : A.variety.left, ∃ V : A.variety.left.Opens, x ∈ V ∧ ∃ h : Γ(L,⊤),
      V ≤ n6SectionStalkOpen L h ∧ n6SectionValue L h V ∈
        Submodule.span Γ(A.variety.left,V) (Set.range (fun j => n6SectionValue L (t j) V)))
    (aff : ∀ j, IsAffineOpen (n6SectionStalkOpen L (t j)))
    (surj : ∀ j, n6SectionAevalSurjective A.variety
      (n6SectionStalkOpen L (t j)) (n6SectionRatio L t j))
    (i : I) (hi : t i ≠ 0) :
    letI := abelian_integral A
    ∃ π : A.variety.left ⟶ space (Option (Fin g)) K,
      let j : Option (Fin g) := none
      let W := π ⁻¹ᵁ U K j
      let q := (π.app (U K j)).hom.comp (chartEquiv K j).toRingHom
      π ≫ projection _ K = A.variety.hom ∧ IsFinite π ∧ IsDominant π ∧
      IsAffineOpen W ∧ Dense (W : Set A.variety.left) ∧
      ∃ (hw : W = n6SectionStalkOpen L (t i)) (hn : Nonempty W),
      letI := hn
      letI := q.toAlgebra
      ∃ (_ : FaithfulSMul (poly K j) Γ(A.variety.left,W))
        (_ : Module.Finite (poly K j) Γ(A.variety.left,W))
        (m : ℕ) (b : Module.Basis (Fin m) (frac K j) (FractionRing Γ(A.variety.left,W)))
        (w : Fin m → Γ(A.variety.left,W)) (B : Matrix (Fin m) (Fin m) (poly K j))
        (δ : Γ(A.variety.left,W)) (a c : ℕ),
        (∀ l, algebraMap Γ(A.variety.left,W) (FractionRing Γ(A.variety.left,W)) (w l) = b l) ∧
        B.det ≠ 0 ∧ (toFrac K j).mapMatrix B = Algebra.traceMatrix (frac K j) b ∧
        q B.det = δ ∧ δ ≠ 0 ∧ (∀ l k, (B l k).totalDegree ≤ 2*a) ∧
        let D := A.variety.left.basicOpen δ
        let ρ := (A.variety.left.presheaf.map (homOfLE (A.variety.left.basicOpen_le δ)).op).hom
        IsAffineOpen D ∧ Dense (D : Set A.variety.left) ∧
        (∃ (E : Over (Spec (.of K))) (d : E ⟶ A.variety),
          EffectiveCartierImmersion d.left ∧ Set.range d.left = (D : Set A.variety.left)ᶜ ∧
          ∀ y : Γ(A.variety.left,W), d.left.app W y = 0 ↔ δ ∣ y) ∧
        (∀ r : K, ρ (q (MvPolynomial.C r)) = algebraMap K Γ(A.variety.left,D) r) ∧
        ∃ u : Γ(A.variety.left,D), ρ δ * u = 1 ∧
          let G := Sum.elim (fun k => ρ (q (MvPolynomial.X k)))
            (Sum.elim (fun l => ρ (w l)) (fun _ : Unit => u))
          Function.Surjective (MvPolynomial.aeval (R := K) G) ∧
          SectionBounds K (fun l => n6SectionRatioRes L t i l hw.le)
            (fun k => q (MvPolynomial.X k)) w δ ∧
          (∀ (M : ℕ) (s : Γ(tensorPower L M,⊤)),
            let x := n6SectionQuotient L (t i) M W hw.le
              (n6SectionValue (tensorPower L M) s W)
            ∃ C : Fin m → poly K j,
              (∑ l, q (C l) * w l) = δ * x ∧
              MvPolynomial.aeval G (n6DeltaPolynomial C 0) = ρ x ∧
              (n6DeltaPolynomial C 0).totalDegree ≤ M + c) ∧
          ∀ σ : K →+* ℂ,
            letI := σ.toAlgebra
            let p := pullback.fst A.variety.hom (fieldSpecMap K ℂ)
            let V := p ⁻¹ᵁ D
            letI : Algebra ℂ Γ((pullback A.variety.hom (fieldSpecMap K ℂ) : Scheme.{0}),V) :=
              sectionAlgebra (A := ambientBase A.variety ℂ) V
            Flat p ∧ IsAffineOpen V ∧ Dense (p ⁻¹' (D : Set A.variety.left)) ∧
            Nonempty (V.toScheme ≅ Spec (.of (ℂ ⊗[K] Γ(A.variety.left,D)))) ∧
            Function.Surjective (MvPolynomial.aeval (R := ℂ)
              (fun k => (p.app D (G k) :
                Γ((pullback A.variety.hom (fieldSpecMap K ℂ) : Scheme.{0}),V)))) := by
  letI := abelian_integral A
  letI := A.noetherian_space
  obtain ⟨π,base,finite,dominant,hW,denseW,hw,hn,data⟩ :=
    n6ActualSectionProjection g A.variety A.proper dim L t gen aff surj i hi
  let j : Option (Fin g) := none
  let W := π ⁻¹ᵁ U K j
  let q := (π.app (U K j)).hom.comp (chartEquiv K j).toRingHom
  letI : Nonempty W := hn
  letI := q.toAlgebra
  obtain ⟨faith,fin,m,b,w,B,δ,a,c,hb,hdet,hB,hδ,nz,deg,scal,u,hu,expand⟩ := data
  let D := A.variety.left.basicOpen δ
  let ρ := (A.variety.left.presheaf.map (homOfLE (A.variety.left.basicOpen_le δ)).op).hom
  let G := Sum.elim (fun k => ρ (q (MvPolynomial.X k)))
    (Sum.elim (fun l => ρ (w l)) (fun _ : Unit => u))
  have hD : IsAffineOpen D := hW.basicOpen δ
  obtain ⟨denseD,cartier⟩ := n6ActualDeltaCartier A L t gen aff surj i W hw δ nz
  have onto : Function.Surjective (MvPolynomial.aeval (R := K) G) :=
    (n6ActualDeltaGenerators A.variety hW q faith fin b w B δ hb hB hδ nz scal u hu).1
  letI : FaithfulSMul (poly K j) Γ(A.variety.left,W) := faith
  letI : Module.Finite (poly K j) Γ(A.variety.left,W) := fin
  have bounds := n6ActualSectionBounds A.variety π base L t i hW hw
  refine ⟨π,base,finite,dominant,hW,denseW,hw,hn,faith,fin,m,b,w,B,δ,a,c,
    hb,hdet,hB,hδ,nz,deg,hD,denseD,cartier,scal,u,hu,onto,?_,expand,?_⟩
  · exact bounds m b w B δ hb hB hδ
  intro σ
  letI := σ.toAlgebra
  obtain ⟨flat,affV,denseV,spec,_,_,_,_,_,genV⟩ :=
    n6ComplexOpenGenerators A.variety D hD denseD.nonempty G onto σ
  exact ⟨flat,affV,denseV,spec,genV⟩

#print axioms n6ActualFixedChart
end
end Q484.Projection
