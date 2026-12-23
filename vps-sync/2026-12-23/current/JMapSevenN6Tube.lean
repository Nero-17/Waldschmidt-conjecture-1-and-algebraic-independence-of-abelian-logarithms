import JMapSevenN6ActualFixedChart
import JMapSevenN6TubeContinuousUnion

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

section
open Q484.ChartFull Q484.Arch Q484.TangentBase Q484.Readout Q484.Tubes
open scoped CategoryTheory.MonObj Topology ENNReal NNReal

def N6MarkedTubes {K I : Type} [Field K] [Fintype I] (A : AbelianVariety K)
    (e : A.variety.left ⟶ space I K) (i : I)
    (f : A.variety.left ⟶ space (Veronese.Coord I) K) : Prop :=
  ∀ σ : K →+* ℂ,
    letI := σ.toAlgebra
    ∀ (E : VectorExtension A)
      (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ),
      complexExponential E exp → Function.Surjective exp →
      ∀ (n g : ℕ) (_t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
        (basis : Module.Basis (Fin (g+1)) ℤ exp.ker)
        (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)),
      (∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) = (z : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))) →
      ∀ (b : Fin (g+1) → ℝ) (B : ℝ), 0 ≤ B →
        let h := fun x => projectiveNorm (projectPoint E e (label exp basis comparison x)) i
        let pole := fun x => projectiveNorm (projectPoint E f (label exp basis comparison x)) none
        ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ R eps : ℝ, 1 ≤ R → eps ≤ (R ^ c)⁻¹ →
          ∀ a : ℝ, |a| ≤ 1 →
            n6Volume (g+1) (n6Bad h b a eps ∪ n6Bad pole b a eps) ≤
              ENNReal.ofReal (C * (R ^ B)⁻¹)

private theorem n6MarkedEstimate {K I : Type} [Field K] [Fintype I] (A : AbelianVariety K)
    (e : A.variety.left ⟶ space I K) (i : I)
    (f : A.variety.left ⟶ space (Veronese.Coord I) K)
    (he : e ⁻¹ᵁ U K i ≠ ⊥) (hf : f ⁻¹ᵁ U K none ≠ ⊥) :
    N6MarkedTubes A e i f := by
  unfold N6MarkedTubes
  intro σ
  letI := σ.toAlgebra
  intro E exp hexp hs n g t basis comparison inc b B hB h pole
  exact n6TubePair h pole b B
    (n6ContinuousProjective hexp hs t basis comparison inc e i he b B hB)
    (n6ContinuousProjective hexp hs t basis comparison inc f none hf b B hB)
end

def N6TubeCut {K : Type} [Field K] (A : AbelianVariety K) (I : Type) [Fintype I] (i : I)
    (W : A.variety.left.Opens) (δ : Γ(A.variety.left,W)) : Prop :=
  let D := A.variety.left.basicOpen δ
  ∃ (e : A.variety.left ⟶ space I K)
    (f : A.variety.left ⟶ space (Veronese.Coord I) K)
    (E : Over (Spec (.of K))) (d : E ⟶ A.variety),
    IsClosedImmersion e ∧ e ≫ projection _ K = A.variety.hom ∧
    IsClosedImmersion f ∧ f ≫ projection _ K = A.variety.hom ∧
    e ⁻¹ᵁ U K i = W ∧ f ⁻¹ᵁ U K none = D ∧
    EffectiveCartierImmersion d.left ∧ HyperplaneCut f none d.left ∧
    Set.range d.left = (D : Set A.variety.left)ᶜ ∧
    (∀ y : Γ(A.variety.left,W), d.left.app W y = 0 ↔ δ ∣ y) ∧
    N6MarkedTubes A e i f

private theorem n6TubeCutOfChart {K I : Type} [Field K] [Fintype I]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) (i : I)
    (W : A.variety.left.Opens) (eq : W = e ⁻¹ᵁ U K i)
    (δ : Γ(A.variety.left,W)) (hn : δ ≠ 0)
    (hd : ((A.variety.left.basicOpen δ) : Set A.variety.left).Nonempty) :
    N6TubeCut A I i W δ := by
  subst W
  have onto : Function.Surjective
      (fun p : poly K i => e.app (U K i) (chartEquiv K i p)) :=
    (e.app_surjective (U K i) (affine_U K i)).comp (chartEquiv K i).surjective
  obtain ⟨p,hp⟩ := onto δ
  obtain ⟨_,_,_,f,cf,bf,_,_,df,E,d,eff,cut,rangeD,_,ideal⟩ :=
    n6OriginalCartierIdeal A e he i p δ hp.symm hn
  refine ⟨e,e ≫ f,E,d,inferInstance,he,cf,bf,rfl,df,eff,cut,rangeD,ideal,?_⟩
  obtain ⟨x,hx⟩ := hd
  apply n6MarkedEstimate
  · have hw := A.variety.left.basicOpen_le δ hx
    intro h
    rw [h] at hw
    exact False.elim hw
  · rw [df]
    intro h
    change x ∈ A.variety.left.basicOpen δ at hx
    rw [h] at hx
    exact False.elim hx

theorem n6Tube {K I : Type} [Field K] [CharZero K] [Fintype I]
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
        N6TubeCut A I i W δ ∧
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
  obtain ⟨π,base,finite,dominant,hW,denseW,hw,hn,faith,fin,m,b,w,B,δ,a,c,
    hb,hdet,hB,hδ,nz,deg,hD,denseD,_,rest⟩ :=
      n6ActualFixedChart g A dim L t gen aff surj i hi
  refine ⟨π,base,finite,dominant,hW,denseW,hw,hn,faith,fin,m,b,w,B,δ,a,c,
    hb,hdet,hB,hδ,nz,deg,hD,denseD,?_,rest⟩
  obtain ⟨e,closed,he,charts⟩ :=
    n6SectionClosedImmersion A.variety.hom L t gen aff surj
  letI : IsClosedImmersion e := closed
  obtain ⟨chart,_⟩ := charts i
  exact n6TubeCutOfChart A e he i _ (hw.trans chart.symm) δ nz denseD.nonempty

#print axioms n6Tube
end
end Q484.Projection
