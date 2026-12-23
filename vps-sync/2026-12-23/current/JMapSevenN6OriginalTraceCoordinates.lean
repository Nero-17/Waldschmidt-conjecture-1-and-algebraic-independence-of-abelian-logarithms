import JMapSevenN6ChosenPolynomialPullback
import JMapSevenN6ProjectionTraceDenominator

open CategoryTheory AlgebraicGeometry
namespace Q484.Projection
open ProjectiveChart Veronese
noncomputable section
open scoped Classical
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- A single choice of trace basis, before any family or smaller open.
The original and transported identities use exactly the same numerators. -/
def N6OriginalTraceOn {X : Scheme.{0}} {W U' : X.Opens}
    {R : Type} [CommRing R] [IsDomain R] [IsDomain Γ(X,W)]
    (first : W = U') (q : R →+* Γ(X,W)) (E : R → Γ(X,U')) : Prop :=
  letI := q.toAlgebra
  let τ := n6NoneTransport first
  ∃ (_ : FaithfulSMul R Γ(X,W)) (_ : Module.Finite R Γ(X,W))
    (m : ℕ) (b : Module.Basis (Fin m) (FractionRing R) (FractionRing Γ(X,W)))
    (w : Fin m → Γ(X,W)) (A : Matrix (Fin m) (Fin m) R) (δ : Γ(X,W)),
    let δ' := τ δ
    (∀ i, algebraMap Γ(X,W) (FractionRing Γ(X,W)) (w i) = b i) ∧
    A.det ≠ 0 ∧
    (algebraMap R (FractionRing R)).mapMatrix A = Algebra.traceMatrix (FractionRing R) b ∧
    q A.det = δ ∧ δ ≠ 0 ∧ δ' = E A.det ∧ δ' ≠ 0 ∧ X.basicOpen δ' = X.basicOpen δ ∧
    ∀ (V : X.Opens) (J : Type) [Finite J] (s : J → Γ(X,V)) (h : X.basicOpen δ' ≤ V),
      let res' := X.presheaf.map (homOfLE (X.basicOpen_le δ')).op
      let val' := X.presheaf.map (homOfLE h).op
      ∃ (n : ℕ) (y : J → Γ(X,W)) (v : J → Fin m → R) (hW : X.basicOpen δ ≤ V),
        let res := X.presheaf.map (homOfLE (X.basicOpen_le δ)).op
        let val := X.presheaf.map (homOfLE hW).op
        let C := fun j i => ∑ k, A.adjugate i k * v j k
        q A.det ≠ 0 ∧ ∀ j,
          res (y j) = res (δ^n) * val (s j) ∧
          (∀ i, algebraMap R (FractionRing R) (v j i) =
            Algebra.trace (FractionRing R) (FractionRing Γ(X,W))
              (b i * algebraMap Γ(X,W) (FractionRing Γ(X,W)) (y j))) ∧
          (∑ i, q (C j i) * w i) = δ * y j ∧
          res (∑ i, q (C j i) * w i) = res (δ^(n+1)) * val (s j) ∧
          (∀ i, τ (q (C j i)) = E (C j i)) ∧
          (∑ i, E (C j i) * τ (w i)) = δ' * τ (y j) ∧
          res' (τ (y j)) = res' (δ'^n) * val' (s j) ∧
          res' (∑ i, E (C j i) * τ (w i)) = res' (δ'^(n+1)) * val' (s j)

private theorem n6TransportTraceOn {X : Scheme.{0}} {W U' : X.Opens}
    {R : Type} [CommRing R] [IsDomain R] [IsDomain Γ(X,W)]
    (first : W = U') (q : R →+* Γ(X,W)) (E : R → Γ(X,U'))
    (pull : ∀ p, n6NoneTransport first (q p) = E p)
    (data : N6TraceDenominatorOn (X:=X) (W:=W) q) :
    N6OriginalTraceOn first q E := by
  subst U'
  have eq : E = ⇑q := funext fun p => (pull p).symm
  subst E
  letI := q.toAlgebra
  obtain ⟨faithful,finite,m,b,w,A,δ,hw,hd,hA,hδ,hn,common⟩ := data
  refine ⟨faithful,finite,m,b,w,A,δ,?_⟩
  intro δ'
  refine ⟨hw,hd,hA,hδ,hn,hδ.symm,hn,rfl,?_⟩
  intro V J inst s h res' val'
  obtain ⟨n,y,v,hq,all⟩ := common V J s h
  refine ⟨n,y,v,h,?_⟩
  intro res val C
  refine ⟨hq,fun j => ?_⟩
  obtain ⟨hy,ht,hs,hl⟩ := all j
  exact ⟨hy,ht,hs,hl,fun _ => rfl,hs,hy,hl⟩

theorem n6OriginalTraceCoordinates {K I : Type} [Field K] [CharZero K] (g : ℕ)
    (X₀ : Over (Spec (.of K))) [IsIntegral X₀.left] [TopologicalSpace.NoetherianSpace X₀.left]
    (proper : IsProper X₀.hom) (dim : topologicalKrullDim X₀.left = g)
    (e : X₀.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = X₀.hom) (i : I)
    (hit : (e ⁻¹' (U K i : Set (space I K))).Nonempty) :
    ∃ v : Option (Fin g) → MvPolynomial I K, ∃ hv : ∀ j, v j ∈ grading I K 1,
      v none = MvPolynomial.X i ∧
      (∀ x : X₀.left, ∃ j, x ∈ e ⁻¹ᵁ Proj.basicOpen (grading I K) (v j)) ∧
      ∃ π : X₀.left ⟶ space (Option (Fin g)) K,
        π ≫ projection _ K = X₀.hom ∧ IsFinite π ∧ IsDominant π ∧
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
          N6OriginalTraceOn (X:=X₀.left) (W:=W) (U':=U') first q E := by
  obtain ⟨v,hv,h0,cover,f,π,base,_,pre,first,_,_,_,frames,finish⟩ :=
    n6_chosen_chart_projection g X₀ dim.le e he i hit
  obtain ⟨fin,dom,red⟩ := finish proper dim
  refine ⟨v,hv,h0,cover,π,base,fin,dom,red,pre,?_⟩
  intro W U' q E
  have hw : Nonempty W := by
    change Nonempty (π ⁻¹ᵁ U K none)
    rw [first]
    obtain ⟨x,hx⟩ := hit
    exact ⟨⟨x,hx⟩⟩
  letI : Nonempty W := hw
  have pull : ∀ p, n6NoneTransport first (q p) = E p :=
    n6_chosen_polynomial_pullback X₀ e he i v hv h0 π base first frames
  obtain ⟨aff,inj,finite,_,traceData⟩ := n6ProjectionTraceDenominator π
  exact ⟨first,hw,aff,inj,finite,pull,n6TransportTraceOn first q E pull traceData⟩

#print axioms n6OriginalTraceCoordinates
end
end Q484.Projection
