import JMapSevenN6ActualFixedChart
import JMapSevenN6DenTraceCommon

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


/-- One polynomial denominator on the base, pulled back to the discriminant
open. The same exponent applies to every member of the given finite family. -/
def N6DenFamily {X : Scheme.{0}} {W : X.Opens} {R J : Type} [CommRing R]
    (q : R →+* Γ(X,W)) {m : ℕ} (w : Fin m → Γ(X,W))
    (B : Matrix (Fin m) (Fin m) R) (δ : Γ(X,W)) (G : J → Γ(X,X.basicOpen δ)) : Prop :=
  let ρ := (X.presheaf.map (homOfLE (X.basicOpen_le δ)).op).hom
  ∃ (n : ℕ) (y : J → Γ(X,W)) (v : J → Fin m → R),
    B.det^(n+1) ≠ 0 ∧ q (B.det^(n+1)) = δ^(n+1) ∧ δ^(n+1) ≠ 0 ∧
    ∀ j, ρ (y j) = ρ (δ^n) * G j ∧
      (∑ i, q (∑ k, B.adjugate i k * v j k) * w i) = δ * y j ∧
      ρ (∑ i, q (∑ k, B.adjugate i k * v j k) * w i) =
        ρ (q (B.det^(n+1))) * G j

theorem n6DenFamilyOnOpen {X : Scheme.{0}} {W : X.Opens}
    (hW : IsAffineOpen W) {R J : Type} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CharZero R] [IsDomain Γ(X,W)] [Finite J]
    [Algebra R Γ(X,W)] [FaithfulSMul R Γ(X,W)] [Module.Finite R Γ(X,W)]
    {m : ℕ} (b : Module.Basis (Fin m) (FractionRing R) (FractionRing Γ(X,W)))
    (w : Fin m → Γ(X,W)) (B : Matrix (Fin m) (Fin m) R) (δ : Γ(X,W))
    (hw : ∀ i, algebraMap Γ(X,W) (FractionRing Γ(X,W)) (w i) = b i)
    (hdet : B.det ≠ 0)
    (hB : (algebraMap R (FractionRing R)).mapMatrix B = Algebra.traceMatrix (FractionRing R) b)
    (hδ : algebraMap R Γ(X,W) B.det = δ) (hne : δ ≠ 0)
    (G : J → Γ(X,X.basicOpen δ)) :
    N6DenFamily (X := X) (W := W) (algebraMap R Γ(X,W)) w B δ G := by
  obtain ⟨tower₁,tower₂,dim⟩ := fractionTower R Γ(X,W)
  have sep : Algebra.IsSeparable (FractionRing R) (FractionRing Γ(X,W)) := by
    infer_instance
  obtain ⟨n,y,v,_,all⟩ := n6DenTraceCommon (R := R) (K := FractionRing R)
    (L := FractionRing Γ(X,W)) (V := X.basicOpen δ) hW b w hw B hB δ hδ hne le_rfl G
  have hp : algebraMap R Γ(X,W) (B.det^(n+1)) = δ^(n+1) := by rw [map_pow,hδ]
  unfold N6DenFamily
  intro ρ
  refine ⟨n,y,v,pow_ne_zero _ hdet,hp,pow_ne_zero _ hne,?_⟩
  intro j
  have val : X.presheaf.map (homOfLE (le_refl (X.basicOpen δ))).op (G j) = G j := by
    change X.presheaf.map (𝟙 (Opposite.op (X.basicOpen δ))) (G j) = G j
    rw [CategoryTheory.Functor.map_id] <;> rfl
  refine ⟨?_,(all j).2.2.1,?_⟩
  · exact (all j).1.trans (congrArg (fun z => ρ (δ^n) * z) val)
  · rw [hp]
    exact (all j).2.2.2.trans (congrArg (fun z => ρ (δ^(n+1)) * z) val)

/-- The fixed chart supplies the finite projection itself. The separate
existence theorem n6_chart_finite_projection would select new chart data. -/
theorem n6Den {K I : Type} [Field K] [CharZero K] [Fintype I]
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
          N6DenFamily (X := A.variety.left) (W := W) q w B δ G ∧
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
  obtain ⟨π,base,finite,dominant,hW,denseW,hw,hn,data⟩ :=
    n6ActualFixedChart g A dim L t gen aff surj i hi
  let j : Option (Fin g) := none
  let W := π ⁻¹ᵁ U K j
  let q := (π.app (U K j)).hom.comp (chartEquiv K j).toRingHom
  letI : Nonempty W := hn
  letI := q.toAlgebra
  obtain ⟨faith,fin,m,b,w,B,δ,a,c,hb,hdet,hB,hδ,nz,deg,hD,denseD,cartier,
    scal,u,hu,onto,bounds,expand,complexData⟩ := data
  letI : FaithfulSMul (poly K j) Γ(A.variety.left,W) := faith
  letI : Module.Finite (poly K j) Γ(A.variety.left,W) := fin
  have normal : IsIntegrallyClosed (poly K j) :=
    UniqueFactorizationMonoid.instIsIntegrallyClosed
  let ρ := (A.variety.left.presheaf.map (homOfLE (A.variety.left.basicOpen_le δ)).op).hom
  let G := Sum.elim (fun k => ρ (q (MvPolynomial.X k)))
    (Sum.elim (fun l => ρ (w l)) (fun _ : Unit => u))
  have den := n6DenFamilyOnOpen (R := poly K j) hW b w B δ hb hdet hB hδ nz G
  exact ⟨π,base,finite,dominant,hW,denseW,hw,hn,faith,fin,m,b,w,B,δ,a,c,
    hb,hdet,hB,hδ,nz,deg,hD,denseD,cartier,scal,u,hu,onto,den,bounds,expand,complexData⟩

#print axioms n6Den
end
end Q484.Projection
