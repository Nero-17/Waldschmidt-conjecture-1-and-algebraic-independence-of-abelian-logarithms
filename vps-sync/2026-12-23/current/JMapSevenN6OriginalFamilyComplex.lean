import JMapSevenN6HomogeneousFamilyGenerators
import JMapSevenN6OriginalDeltaCut
import JMapSevenN6OriginalDeltaLocalization
import JMapSevenN6ComplexOpenGenerators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
namespace Q484.Projection
open ProjectiveChart Veronese
noncomputable section
open scoped Classical TensorProduct
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.weightedGradedAlgebra sectionAlgebra
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096

def N6ComplexSamples {K Z J R : Type} [Field K] [CommRing R] [Algebra K R]
    (Y : Over (Spec (.of K))) (D : Y.left.Opens) (G : Z → Γ(Y.left,D))
    (F : Z → R) (Q : J → MvPolynomial Z K) (s : J → Γ(Y.left,D)) (b : ℕ) : Prop :=
  ∀ σ : K →+* ℂ,
    letI := σ.toAlgebra
    let p := pullback.fst Y.hom (fieldSpecMap K ℂ)
    let W := p ⁻¹ᵁ D
    letI : Algebra ℂ Γ((pullback Y.hom (fieldSpecMap K ℂ) : Scheme.{0}),W) :=
      sectionAlgebra (A := ambientBase Y ℂ) W
    let Gσ := fun i => (p.app D (G i) : Γ((pullback Y.hom (fieldSpecMap K ℂ) : Scheme.{0}),W))
    Flat p ∧ IsAffineOpen W ∧ Dense (p ⁻¹' (D : Set Y.left)) ∧
    ∃ e : Γ((pullback Y.hom (fieldSpecMap K ℂ) : Scheme.{0}),W) ≃ₐ[ℂ] (ℂ ⊗[K] R),
      (∀ i, e (Gσ i) = (1 : ℂ) ⊗ₜ[K] F i) ∧
      Function.Surjective (MvPolynomial.aeval (R := ℂ) Gσ) ∧
      (∀ P : MvPolynomial Z K, MvPolynomial.aeval Gσ (MvPolynomial.map σ P) =
        p.app D (MvPolynomial.aeval G P)) ∧
      ∀ j, MvPolynomial.aeval Gσ (MvPolynomial.map σ (Q j)) = p.app D (s j) ∧
        (MvPolynomial.map σ (Q j)).totalDegree ≤ (Q j).totalDegree ∧
        (MvPolynomial.map σ (Q j)).totalDegree ≤ b

private theorem n6SamplesOf {K Z J R : Type} [Field K] [CommRing R] [Algebra K R]
    (Y : Over (Spec (.of K))) [IsIntegral Y.left] (D : Y.left.Opens) (G : Z → Γ(Y.left,D))
    (F : Z → R) (Q : J → MvPolynomial Z K) (s : J → Γ(Y.left,D)) (b : ℕ)
    (aff : IsAffineOpen D) (hne : (D : Set Y.left).Nonempty)
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) G))
    (θ : Γ(Y.left,D) ≃ₐ[K] R) (ht : ∀ i, θ (G i) = F i)
    (hq : ∀ j, MvPolynomial.aeval G (Q j) = s j ∧ (Q j).totalDegree ≤ b) :
    N6ComplexSamples Y D G F Q s b := by
  intro σ
  letI : Algebra K ℂ := σ.toAlgebra
  let p := pullback.fst Y.hom (fieldSpecMap K ℂ)
  let W := p ⁻¹ᵁ D
  letI : Algebra ℂ Γ((pullback Y.hom (fieldSpecMap K ℂ) : Scheme.{0}),W) :=
    sectionAlgebra (A := ambientBase Y ℂ) W
  let Gσ := fun i => (p.app D (G i) : Γ((pullback Y.hom (fieldSpecMap K ℂ) : Scheme.{0}),W))
  obtain ⟨flat,aw,dense,_,e,_,_,hc,hg,sur⟩ := n6ComplexOpenGenerators Y D aff hne G gen σ
  let E := Algebra.TensorProduct.congr (AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ) θ
  have ev (P : MvPolynomial Z K) : MvPolynomial.aeval Gσ (MvPolynomial.map σ P) =
      p.app D (MvPolynomial.aeval G P) := by
    have hs : (algebraMap ℂ Γ((pullback Y.hom (fieldSpecMap K ℂ) : Scheme.{0}),W)).comp σ =
        (p.app D).hom.comp (algebraMap K Γ(Y.left,D)) := RingHom.ext fun k => (hc k).symm
    change _ = (p.app D).hom (MvPolynomial.aeval G P)
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
      MvPolynomial.eval₂_comp_left, hs]
    all_goals rfl
  refine ⟨flat,aw,dense,e.trans E,?_,sur,ev,?_⟩
  · intro i
    change E (e (p.app D (G i))) = _
    rw [hg, ← ht]
    all_goals rfl
  · intro j
    have le : (MvPolynomial.map σ (Q j)).totalDegree ≤ (Q j).totalDegree :=
      Finset.sup_mono (MvPolynomial.support_map_subset σ (Q j))
    exact ⟨(ev _).trans (congrArg (p.app D) (hq j).1),le,le.trans (hq j).2⟩

def N6ComplexCut {K I : Type} [Field K] {g : ℕ} (A : AbelianVariety K)
    (e : A.variety.left ⟶ space I K) (i : I) (v : Option (Fin g) → MvPolynomial I K)
    (T : MvPolynomial {j : Option (Fin g) // j ≠ none} K) (D : A.variety.left.Opens) : Prop :=
  let p := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j : {j : Option (Fin g) // j ≠ none} => specialize K i (v j.val)) T
  let d := p.totalDegree
  let H := MvPolynomial.X i * chartHomogenize i p d
  0 < d+1 ∧ H.IsHomogeneous (d+1) ∧ specialize K i H = p ∧
    e ⁻¹ᵁ Proj.basicOpen (grading I K) H = D ∧ IsAffineOpen D ∧ Dense (D : Set A.variety.left) ∧
    ∃ f : space I K ⟶ space (Coord I) K, IsClosedImmersion (e ≫ f) ∧
      (e ≫ f) ≫ projection (Coord I) K = A.variety.hom ∧
      (∀ k, f ⁻¹ᵁ U K k = Proj.basicOpen (grading I K) (forms H d k)) ∧
      (e ≫ f) ⁻¹ᵁ U K none = D

def N6OriginalFamilyComplexOn {K H I : Type} [Field K] (Y : Over (Spec (.of K))) {W U' : Y.left.Opens}
    (cut : MvPolynomial H K → Y.left.Opens → Prop) [IsDomain Γ(Y.left,W)]
    (first : W = U') (q : (MvPolynomial H K) →+* Γ(Y.left,W)) (E : (MvPolynomial H K) → Γ(Y.left,U'))
    (F : MvPolynomial I K → Γ(Y.left,W)) : Prop :=
  letI := q.toAlgebra
  let τ := n6NoneTransport first
  ∃ (_ : FaithfulSMul (MvPolynomial H K) Γ(Y.left,W)) (_ : Module.Finite (MvPolynomial H K) Γ(Y.left,W))
    (m : ℕ) (b : Module.Basis (Fin m) (FractionRing (MvPolynomial H K)) (FractionRing Γ(Y.left,W)))
    (w : Fin m → Γ(Y.left,W)) (A : Matrix (Fin m) (Fin m) (MvPolynomial H K)) (δ : Γ(Y.left,W)),
    let δ' := τ δ
    (∀ i, algebraMap Γ(Y.left,W) (FractionRing Γ(Y.left,W)) (w i) = b i) ∧
    A.det ≠ 0 ∧
    (algebraMap (MvPolynomial H K) (FractionRing (MvPolynomial H K))).mapMatrix A = Algebra.traceMatrix (FractionRing (MvPolynomial H K)) b ∧
    q A.det = δ ∧ δ ≠ 0 ∧ δ' = E A.det ∧ δ' ≠ 0 ∧ Y.left.basicOpen δ' = Y.left.basicOpen δ ∧
    let D := Y.left.basicOpen δ'
    let ρ := Y.left.presheaf.map (homOfLE (Y.left.basicOpen_le δ')).op
    let t := fun l : H => ρ (E (MvPolynomial.X l))
    let b' := fun i => ρ (τ (w i))
    ∃ u : Γ(Y.left,D), ρ δ' * u = 1 ∧
      let G := Sum.elim t (Sum.elim b' (fun _ : Unit => u))
      ∃ a : ℕ, (∀ i k, (A i k).totalDegree ≤ 2*a) ∧
      (∀ (M : ℕ) (P : MvPolynomial I K), P.IsHomogeneous M →
        let x := F P
        ∃ v : Fin m → MvPolynomial H K,
          let C := fun i => ∑ k, A.adjugate i k * v k
          (∀ l, algebraMap (MvPolynomial H K) (FractionRing (MvPolynomial H K)) (v l) =
            Algebra.trace (FractionRing (MvPolynomial H K)) (FractionRing Γ(Y.left,W))
              (b l * algebraMap Γ(Y.left,W) (FractionRing Γ(Y.left,W)) x)) ∧
          (∀ l, (v l).totalDegree ≤ M+a) ∧
          (∑ i, q (C i) * w i) = δ * x ∧
          (∀ i, (C i).totalDegree ≤ (m-1)*(2*a)+M+a) ∧
          MvPolynomial.aeval (R := K) G (n6DeltaPolynomial C 0) = ρ (τ x) ∧
          (n6DeltaPolynomial C 0).totalDegree ≤ (m-1)*(2*a)+M+a+2) ∧
      cut A.det D ∧ Function.Surjective (MvPolynomial.aeval (R := K) G) ∧
      let incB := algebraMap Γ(Y.left,U') (Localization.Away δ')
      letI := (incB.comp (algebraMap K Γ(Y.left,U'))).toAlgebra
      let z : Localization.Away δ' := IsLocalization.Away.invSelf δ'
      let L := Sum.elim (fun l : H => incB (E (MvPolynomial.X l)))
        (Sum.elim (fun i => incB (τ (w i))) (fun _ : Unit => z))
      ∃ θ : Γ(Y.left,D) ≃ₐ[K] Localization.Away δ',
      (∀ r, θ (ρ r) = incB r) ∧ (∀ k, θ (G k) = L k) ∧
      Function.Surjective (MvPolynomial.aeval (R := K) L) ∧
      ∀ (V : Y.left.Opens) (J : Type) [Finite J]
        (s : J → Γ(Y.left,V)) (h : D ≤ V),
        let res := Y.left.presheaf.map (homOfLE h).op
        ∃ (n M : ℕ) (P : J → MvPolynomial I K) (v : J → Fin m → MvPolynomial H K),
          (∀ j,
               let x := F (P j)
               let C := fun i => ∑ k, A.adjugate i k * v j k
               (P j).IsHomogeneous M ∧
               ρ (τ x) = (ρ δ')^n * res (s j) ∧
               (∀ l, algebraMap (MvPolynomial H K) (FractionRing (MvPolynomial H K)) (v j l) =
                 Algebra.trace (FractionRing (MvPolynomial H K)) (FractionRing Γ(Y.left,W))
                   (b l * algebraMap Γ(Y.left,W) (FractionRing Γ(Y.left,W)) x)) ∧
               (∀ l, (v j l).totalDegree ≤ M+a) ∧
               (∑ i, q (C i) * w i) = δ * x ∧
               (∀ i, (C i).totalDegree ≤ (m-1)*(2*a)+M+a) ∧
               MvPolynomial.aeval (R := K) G (n6DeltaPolynomial C n) = res (s j) ∧
               (n6DeltaPolynomial C n).totalDegree ≤ (m-1)*(2*a)+M+a+n+2
          ) ∧ N6ComplexSamples Y D G L
            (fun j => n6DeltaPolynomial (fun i => ∑ k, A.adjugate i k * v j k) n)
            (fun j => res (s j)) ((m-1)*(2*a)+M+a+n+2)

theorem n6OriginalFamilyComplex {K I : Type} [Field K] [CharZero K] (g : ℕ)
    (A : AbelianVariety K) (dim : topologicalKrullDim A.variety.left = g)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) (i : I)
    (hit : (e ⁻¹' (U K i : Set (space I K))).Nonempty) :
    letI := abelian_integral A;
    ∃ v : Option (Fin g) → MvPolynomial I K, ∃ hv : ∀ j, v j ∈ grading I K 1,
      v none = MvPolynomial.X i ∧
      (∀ x : A.variety.left, ∃ j, x ∈ e ⁻¹ᵁ Proj.basicOpen (grading I K) (v j)) ∧
      ∃ π : A.variety.left ⟶ space (Option (Fin g)) K,
        π ≫ projection _ K = A.variety.hom ∧ IsFinite π ∧ IsDominant π ∧
        AlgebraicGeometry.IsReduced (space (Option (Fin g)) K) ∧
        (∀ j, π ⁻¹ᵁ U K j = e ⁻¹ᵁ Proj.basicOpen (grading I K) (v j)) ∧
        let W := π ⁻¹ᵁ U K none
        let U' := e ⁻¹ᵁ U K i
        let q := (π.app (U K none)).hom.comp (chartEquiv K none).toRingHom
        let E := fun p : MvPolynomial {j : Option (Fin g) // j ≠ none} K =>
          e.app (U K i) (chartEquiv K i (MvPolynomial.eval₂Hom MvPolynomial.C
            (fun j : {j : Option (Fin g) // j ≠ none} => specialize K i (v j.val)) p))
        ∃ first : W = U', ∃ hw : Nonempty W, letI := hw;
          IsAffineOpen W ∧ Function.Injective q ∧ q.Finite ∧
          (∀ p, n6NoneTransport first (q p) = E p) ∧
          N6OriginalFamilyComplexOn A.variety (N6ComplexCut A e i v) first q E (fun P : MvPolynomial I K =>
            (n6NoneTransport first).symm (e.app (U K i) (chartEquiv K i (specialize K i P)))) := by
  letI := abelian_integral A
  letI : CompactSpace A.variety.left := QuasiCompact.compactSpace_of_compactSpace A.variety.hom
  letI : AlgebraicGeometry.IsNoetherian A.variety.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian A.variety.hom }
  obtain ⟨v,hv,h0,cover,π,base,fin,dom,red,pre,first,hw,aff,inj,finite,pull,data⟩ :=
    n6HomogeneousFamilyGenerators g A.variety A.proper dim e he i hit
  refine ⟨v,hv,h0,cover,π,base,fin,dom,red,pre,?_⟩
  intro W U' q E
  letI : Nonempty W := hw
  refine ⟨first,hw,aff,inj,finite,pull,?_⟩
  letI := q.toAlgebra
  obtain ⟨faith,modfin,m,b,w,T,δ,hb,hd,hT,hδ,hn,hE,hne,ho,u,hu,a,hdeg,expand,fam,gen⟩ := data
  let τ := n6NoneTransport first
  refine ⟨faith,modfin,m,b,w,T,δ,?_⟩
  intro δ'
  refine ⟨hb,hd,hT,hδ,hn,hE,hne,ho,?_⟩
  intro D ρ t b'
  letI : Algebra K Γ(A.variety.left,D) := sectionAlgebra (A := A.variety) D
  refine ⟨u,hu,?_⟩
  intro G
  obtain ⟨pos,hom,spec,eq,ad,dense,_,reemb⟩ := n6OriginalDeltaCut A e he i v T δ' hE hne
  refine ⟨a,hdeg,expand,⟨pos,hom,spec,eq,ad,dense,reemb⟩,gen,?_⟩
  intro incB
  letI : Algebra K (Localization.Away δ') :=
    (incB.comp (algebraMap K Γ(A.variety.left,U'))).toAlgebra
  intro z L
  obtain ⟨θ,hr,_,_,_,ht,sur⟩ := n6OriginalDeltaLocalization A.variety
    ((affine_U K i).preimage e) δ' (fun l => E (MvPolynomial.X l)) (fun k => τ (w k)) u hu gen
  refine ⟨θ,hr,ht,sur,?_⟩
  intro V J inst s h res
  obtain ⟨n,M,P,r,hP⟩ := fam V J s h
  refine ⟨n,M,P,r,hP,?_⟩
  apply n6SamplesOf A.variety D G L _ _ _ ad dense.nonempty gen θ ht
  intro j
  exact (hP j).2.2.2.2.2.2

#print axioms n6OriginalFamilyComplex
end
end Q484.Projection
