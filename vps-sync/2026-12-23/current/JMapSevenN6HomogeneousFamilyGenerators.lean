import JMapSevenN6HomogeneousTraceExpansion
import Q484.Projection.Homogenize
import Q484.Projection.GGKFractions

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Projection
open ProjectiveChart Veronese
noncomputable section
open scoped Classical
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.weightedGradedAlgebra sectionAlgebra
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096

private theorem n6FamilyPower {K H S : Type} [Field K] [CommRing S] [Algebra K S]
    {m : ℕ} (G : H ⊕ (Fin m ⊕ Unit) → S) (C : Fin m → MvPolynomial H K)
    (n d : ℕ) (z y : S) (hu : z * G (.inr (.inr ())) = 1)
    (he : MvPolynomial.aeval G (n6DeltaPolynomial C 0) = z^n * y)
    (hd : (n6DeltaPolynomial C 0).totalDegree ≤ d+2) :
    MvPolynomial.aeval G (n6DeltaPolynomial C n) = y ∧
    (n6DeltaPolynomial C n).totalDegree ≤ d+n+2 := by
  let l : H ⊕ (Fin m ⊕ Unit) := .inr (.inr ())
  have eq : n6DeltaPolynomial C n =
      n6DeltaPolynomial C 0 * MvPolynomial.X l ^ n := by
    unfold n6DeltaPolynomial l
    rw [pow_one,pow_succ',mul_assoc]
  rw [eq]
  constructor
  · rw [map_mul,he,map_pow,MvPolynomial.aeval_X,mul_right_comm,← mul_pow]
    rw [show z * G l = 1 from hu,one_pow,one_mul]
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_X_pow]
    omega

private theorem n6FamilyLift {K I : Type} [Field K] {X : Scheme.{0}}
    (e : X ⟶ space I K) [IsClosedImmersion e] (i : I)
    {J : Type} [Finite J] (y : J → Γ(X,e ⁻¹ᵁ U K i)) :
    ∃ (M : ℕ) (P : J → MvPolynomial I K), ∀ j,
      (P j).IsHomogeneous M ∧
      e.app (U K i) (chartEquiv K i (specialize K i (P j))) = y j := by
  letI := Fintype.ofFinite J
  have surj : Function.Surjective (fun p : poly K i => e.app (U K i) (chartEquiv K i p)) :=
    (e.app_surjective (U K i) (affine_U K i)).comp (chartEquiv K i).surjective
  choose p hp using fun j => surj (y j)
  let M := Finset.univ.sup fun j => (p j).totalDegree
  have bound (j : J) : (p j).totalDegree ≤ M :=
    Finset.le_sup (f := fun j => (p j).totalDegree) (Finset.mem_univ j)
  choose P hP hspec using fun j => exists_homogeneous_specialize i (p j) (bound j)
  refine ⟨M,P,fun j => ⟨hP j,?_⟩⟩
  rw [hspec]
  exact hp j

def N6HomogeneousFamilyOn {K H I : Type} [Field K] (Y : Over (Spec (.of K))) {W U' : Y.left.Opens}
    [IsDomain Γ(Y.left,W)]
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
      let family : Prop := ∀ (V : Y.left.Opens) (J : Type) [Finite J]
        (s : J → Γ(Y.left,V)) (h : D ≤ V),
        let res := Y.left.presheaf.map (homOfLE h).op
        ∃ (n M : ℕ) (P : J → MvPolynomial I K) (v : J → Fin m → MvPolynomial H K),
          ∀ j,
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
      family ∧ Function.Surjective (MvPolynomial.aeval (R := K) G)

private theorem n6ExtendFamily {K H I : Type} [Field K] (Y : Over (Spec (.of K)))
    {W U' : Y.left.Opens} [IsDomain Γ(Y.left,W)] (first : W = U')
    (q : MvPolynomial H K →+* Γ(Y.left,W)) (E : MvPolynomial H K → Γ(Y.left,U'))
    (F : MvPolynomial I K → Γ(Y.left,W)) (aff : IsAffineOpen U')
    (lift : ∀ {J : Type} [Finite J] (y : J → Γ(Y.left,U')),
      ∃ (M : ℕ) (P : J → MvPolynomial I K), ∀ j,
        (P j).IsHomogeneous M ∧ n6NoneTransport first (F (P j)) = y j)
    (data : N6HomogeneousExpansionOn Y first q E F) :
    N6HomogeneousFamilyOn Y first q E F := by
  letI := q.toAlgebra
  obtain ⟨faith,finite,m,b,w,A,δ,hw,hd,hA,hδ,hn,hE,hne,ho,u,hu,a,hdeg,expand⟩ := data
  let τ := n6NoneTransport first
  refine ⟨faith,finite,m,b,w,A,δ,?_⟩
  intro δ'
  refine ⟨hw,hd,hA,hδ,hn,hE,hne,ho,?_⟩
  intro D ρ t b'
  letI : Algebra K Γ(Y.left,D) := sectionAlgebra (A := Y) D
  refine ⟨u,hu,?_⟩
  intro G
  refine ⟨a,hdeg,expand,?_⟩
  intro family
  have fam : family := by
    unfold family
    intro V J inst s h res
    obtain ⟨n,y,hy⟩ := ggk_fractions aff δ' h s
    obtain ⟨M,P,hP⟩ := lift y
    choose v hv using fun j => expand M (P j) (hP j).1
    refine ⟨n,M,P,v,?_⟩
    intro j x C
    have cleared : ρ (τ x) = (ρ δ')^n * res (s j) := by
      change ρ (n6NoneTransport first (F (P j))) = _
      rw [(hP j).2,← map_pow]
      exact hy j
    obtain ⟨tr,vd,num,cd,eval,degree⟩ := hv j
    refine ⟨(hP j).1,cleared,tr,vd,num,cd,?_⟩
    exact n6FamilyPower G C n ((m-1)*(2*a)+M+a) (ρ δ') (res (s j)) hu
      (eval.trans cleared) degree
  refine ⟨fam,?_⟩
  intro y
  obtain ⟨n,M,P,v,hv⟩ := fam D Unit (fun _ => y) le_rfl
  obtain ⟨_,_,_,_,_,_,val,_⟩ := hv ()
  refine ⟨n6DeltaPolynomial (fun i => ∑ k, A.adjugate i k * v () k) n,?_⟩
  exact val.trans (ConcreteCategory.congr_hom (Y.left.presheaf.map_id (Opposite.op D)) y)

theorem n6HomogeneousFamilyGenerators {K I : Type} [Field K] [CharZero K] (g : ℕ)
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
          N6HomogeneousFamilyOn X₀ first q E (fun P : MvPolynomial I K =>
            (n6NoneTransport first).symm (e.app (U K i) (chartEquiv K i (specialize K i P)))) := by
  obtain ⟨v,hv,h0,cover,π,base,fin,dom,red,pre,first,hw,aff,inj,finite,pull,data⟩ :=
    n6HomogeneousTraceExpansion g X₀ proper dim e he i hit
  refine ⟨v,hv,h0,cover,π,base,fin,dom,red,pre,?_⟩
  intro W U' q E
  letI : Nonempty W := hw
  let F := fun P : MvPolynomial I K =>
    (n6NoneTransport first).symm (e.app (U K i) (chartEquiv K i (specialize K i P)))
  refine ⟨first,hw,aff,inj,finite,pull,?_⟩
  refine n6ExtendFamily X₀ first q E F (first ▸ aff) ?_ data
  intro J inst y
  obtain ⟨M,P,hP⟩ := n6FamilyLift e i y
  refine ⟨M,P,fun j => ⟨(hP j).1,?_⟩⟩
  exact ((n6NoneTransport first).apply_symm_apply _).trans (hP j).2

#print axioms n6HomogeneousFamilyGenerators
end
end Q484.Projection
