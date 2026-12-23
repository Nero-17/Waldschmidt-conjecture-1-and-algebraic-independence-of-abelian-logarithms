import JMapSevenN6OriginalDeltaGenerators
import JMapSevenN6FixedTraceDegrees
import JMapSevenN6HomogeneousInverseRepresentative
import JMapSevenN6TraceCofactorDegrees
import Q484.Projection.Regular
import Q484.Projection.LocalizedClear
import Q484.Projection.Basis
open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Projection
open ProjectiveChart Veronese
noncomputable section
open scoped Classical
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.weightedGradedAlgebra sectionAlgebra
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096
private theorem n6HTEval {K H T S : Type} [Field K] [CommRing T] [CommRing S]
    [Algebra K S] {m : ℕ} (res : T →+* S) (E : MvPolynomial H K → T)
    (t : H → S) (b : Fin m → T) (δ : T) (u : S) (hu : res δ * u = 1)
    (he : ∀ p, MvPolynomial.aeval t p = res (E p))
    (C : Fin m → MvPolynomial H K) (x : T)
    (eq : (∑ i, E (C i) * b i) = δ * x) :
    let G := Sum.elim t (Sum.elim (fun i => res (b i)) (fun _ : Unit => u))
    MvPolynomial.aeval G (n6DeltaPolynomial C 0) = res x := by
  intro G
  have num : MvPolynomial.aeval G
      (∑ i, MvPolynomial.rename (Sum.inl : H → H ⊕ (Fin m ⊕ Unit)) (C i) * MvPolynomial.X (Sum.inr (Sum.inl i))) =
      res (∑ i, E (C i) * b i) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, MvPolynomial.aeval_rename, MvPolynomial.aeval_X, map_mul]
    change MvPolynomial.aeval t (C i) * res (b i) = _
    rw [he]
  unfold n6DeltaPolynomial
  rw [pow_one, map_mul, num, eq, map_mul, MvPolynomial.aeval_X]
  change res δ * res x * u = res x
  rw [mul_right_comm, hu, one_mul]

private theorem n6HTAeval {K H S : Type} [Field K] [CommRing S] [Algebra K S]
    (φ : MvPolynomial H K →+* S) (t : H → S)
    (hc : ∀ a, φ (MvPolynomial.C a) = algebraMap K S a)
    (hx : ∀ i, φ (MvPolynomial.X i) = t i) :
    ∀ p : MvPolynomial H K, MvPolynomial.aeval t p = φ p := by
  have h : (MvPolynomial.aeval (R := K) t).toRingHom = φ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact (MvPolynomial.aeval_C t a).trans (hc a).symm
    · intro i
      exact (MvPolynomial.aeval_X (R := K) t i).trans (hx i).symm
  exact fun p => DFunLike.congr_fun h p

private theorem n6HTRes {K : Type} [Field K] (Y : Over (Spec (.of K)))
    {U V : Y.left.Opens} (h : V ≤ U) (a : K) :
    Y.left.presheaf.map (homOfLE h).op (algebraMap K Γ(Y.left,U) a) =
      algebraMap K Γ(Y.left,V) a := by
  have eq : ((Scheme.ΓSpecIso (.of K)).inv ≫ Y.hom.appLE ⊤ U (by simp)) ≫
      Y.left.presheaf.map (homOfLE h).op =
      (Scheme.ΓSpecIso (.of K)).inv ≫ Y.hom.appLE ⊤ V (by simp) := by
    rw [Category.assoc, Scheme.Hom.appLE_map]
  exact ConcreteCategory.congr_hom eq a

private theorem n6HTScalar {K I : Type} [Field K]
    (Y : Over (Spec (.of K))) (f : Y.left ⟶ space I K)
    (hf : f ≫ projection I K = Y.hom) (i : I) (hV : IsAffineOpen (f ⁻¹ᵁ U K i))
    (a : K) :
    f.app (U K i) (chartEquiv K i (MvPolynomial.C a)) =
      algebraMap K Γ(Y.left,f ⁻¹ᵁ U K i) a := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec f (affine_U K i) hV le_rfl
  rw [Scheme.Hom.appLE_eq_app] at h
  have he : CommRingCat.ofHom ((chartEquiv K i).toRingHom.comp MvPolynomial.C) ≫ f.app (U K i) =
      CommRingCat.ofHom (algebraMap K Γ(Y.left,f ⁻¹ᵁ U K i)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← chart_projection, ← Category.assoc (affine_U K i).isoSpec.inv]
    change Spec.map (f.app (U K i)) ≫ (affine_U K i).fromSpec ≫ projection I K = _
    rw [← Category.assoc (Spec.map (f.app (U K i))), h, Category.assoc, hf]
    exact sectionAlgebra_fromSpec (A := Y) _ hV
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) a

private theorem n6HTDegree {K H : Type} [Field K] {m : ℕ}
    (C : Fin m → MvPolynomial H K) (d : ℕ) (hc : ∀ i, (C i).totalDegree ≤ d) :
    (n6DeltaPolynomial C 0).totalDegree ≤ d + 2 := by
  unfold n6DeltaPolynomial
  rw [pow_one]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_X]
  refine Nat.add_le_add_right (show _ ≤ d + 1 from ?_) 1
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_X]
  exact Nat.add_le_add_right ((MvPolynomial.totalDegree_rename_le _ _).trans (hc i)) _

def N6HomogeneousExpansionOn {K H I : Type} [Field K] (Y : Over (Spec (.of K))) {W U' : Y.left.Opens}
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
      ∀ (M : ℕ) (P : MvPolynomial I K), P.IsHomogeneous M →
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
          (n6DeltaPolynomial C 0).totalDegree ≤ (m-1)*(2*a)+M+a+2

/-- Keep the fraction tower abstract while clearing the fixed trace matrix.
Only the vector, never a replacement matrix, leaves this lemma. -/
private theorem n6HTTrace {R B : Type} [CommRing R] [IsDomain R] [CharZero R]
    [IsIntegrallyClosed R] [CommRing B] [IsDomain B] [Algebra R B]
    [FaithfulSMul R B] [Module.Finite R B] {m : ℕ}
    (b : Module.Basis (Fin m) (FractionRing R) (FractionRing B))
    (w : Fin m → B) (A : Matrix (Fin m) (Fin m) R)
    (hw : ∀ i, algebraMap B (FractionRing B) (w i) = b i)
    (hA : (algebraMap R (FractionRing R)).mapMatrix A =
      Algebra.traceMatrix (FractionRing R) b) (x : B) :
    ∃ v : Fin m → R,
      (∀ i, algebraMap R (FractionRing R) (v i) =
        Algebra.trace (FractionRing R) (FractionRing B)
          (b i * algebraMap B (FractionRing B) x)) ∧
      (∑ i, algebraMap R B (∑ k, A.adjugate i k * v k) * w i) =
        algebraMap R B A.det * x := by
  obtain ⟨t₁,t₂,dim⟩ := fractionTower R B
  have sep : Algebra.IsSeparable (FractionRing R) (FractionRing B) := by infer_instance
  obtain ⟨_,_,_,traces⟩ := regular_trace_data (R := R) b w hw
  obtain ⟨v,hv⟩ := traces x
  exact ⟨v,hv,trace_clear b w hw x A v hA hv⟩

private theorem n6HTNormal (K H : Type) [Field K] :
    IsIntegrallyClosed (MvPolynomial H K) := UniqueFactorizationMonoid.instIsIntegrallyClosed

private theorem n6HTFromDelta {K H I : Type} [Field K] [CharZero K]
    (Y : Over (Spec (.of K))) {W U' : Y.left.Opens} [IsDomain Γ(Y.left,W)]
    (first : W = U') (q : MvPolynomial H K →+* Γ(Y.left,W))
    (E : MvPolynomial H K → Γ(Y.left,U')) (F : MvPolynomial I K → Γ(Y.left,W))
    (pull : ∀ p, n6NoneTransport first (q p) = E p)
    (hc : ∀ a : K, q (MvPolynomial.C a) = algebraMap K Γ(Y.left,W) a)
    (data : N6OriginalDeltaOn Y first q E)
    (bounds : letI := q.toAlgebra
      ∀ [FaithfulSMul (MvPolynomial H K) Γ(Y.left,W)] [Module.Finite (MvPolynomial H K) Γ(Y.left,W)]
        {m : ℕ} (b : Module.Basis (Fin m) (FractionRing (MvPolynomial H K)) (FractionRing Γ(Y.left,W)))
        (w : Fin m → Γ(Y.left,W)) (A : Matrix (Fin m) (Fin m) (MvPolynomial H K)),
        (∀ i, algebraMap Γ(Y.left,W) (FractionRing Γ(Y.left,W)) (w i) = b i) →
        (algebraMap (MvPolynomial H K) (FractionRing (MvPolynomial H K))).mapMatrix A =
          Algebra.traceMatrix (FractionRing (MvPolynomial H K)) b →
        ∃ a : ℕ, (∀ i k, (A i k).totalDegree ≤ 2*a) ∧
          ∀ (M : ℕ) (P : MvPolynomial I K), P.IsHomogeneous M →
            ∀ v : Fin m → MvPolynomial H K,
              (∀ l, algebraMap (MvPolynomial H K) (FractionRing (MvPolynomial H K)) (v l) =
                Algebra.trace (FractionRing (MvPolynomial H K)) (FractionRing Γ(Y.left,W))
                  (b l * algebraMap Γ(Y.left,W) (FractionRing Γ(Y.left,W)) (F P))) →
              ∀ l, (v l).totalDegree ≤ M+a) :
    N6HomogeneousExpansionOn Y first q E F := by
  subst U'
  have heq : E = ⇑q := funext fun p => (pull p).symm
  subst E
  letI := q.toAlgebra
  obtain ⟨faith,finite,m,b,w,A,δ,hw,hd,hA,hδ,hn,hE,hne,ho,u,hu,_⟩ := data
  obtain ⟨a,hdeg,hbound⟩ := bounds b w A hw hA
  have normal : IsIntegrallyClosed (MvPolynomial H K) := n6HTNormal K H
  have traces := n6HTTrace (R := MvPolynomial H K) (B := Γ(Y.left,W)) b w A hw hA
  refine ⟨faith,finite,m,b,w,A,δ,?_⟩
  intro δ'
  refine ⟨hw,hd,hA,hδ,hn,hE,hne,ho,?_⟩
  intro D ρ t b'
  letI : Algebra K Γ(Y.left,D) := sectionAlgebra (A := Y) D
  refine ⟨u,hu,?_⟩
  intro G
  have he : ∀ p : MvPolynomial H K, MvPolynomial.aeval t p = ρ (q p) := by
    refine n6HTAeval (ρ.hom.comp q) t ?_ ?_
    · intro a
      change ρ (q (MvPolynomial.C a)) = _
      rw [hc]
      exact n6HTRes Y (Y.left.basicOpen_le δ') a
    · intro i
      rfl
  refine ⟨a,hdeg,?_⟩
  intro M P hp x
  obtain ⟨v,hv,cleared⟩ := traces x
  have hvd := hbound M P hp v hv
  have hcd := (n6TraceCofactorDegrees A a hdeg).2.2 M v hvd
  refine ⟨v,?_⟩
  intro C
  have eq : (∑ i, q (C i) * w i) = δ * x :=
    cleared.trans (congrArg (fun z => z * x) hδ)
  refine ⟨hv,hvd,eq,hcd,?_,n6HTDegree C _ hcd⟩
  exact n6HTEval ρ.hom q t w δ' u hu he C x eq

theorem n6HomogeneousTraceExpansion {K I : Type} [Field K] [CharZero K] (g : ℕ)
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
          N6HomogeneousExpansionOn X₀ first q E (fun P : MvPolynomial I K =>
            (n6NoneTransport first).symm (e.app (U K i) (chartEquiv K i (specialize K i P)))) := by
  obtain ⟨v,hv,h0,cover,π,base,fin,dom,red,pre,first,hw,aff,inj,finite,pull,data⟩ :=
    n6OriginalDeltaGenerators g X₀ proper dim e he i hit
  refine ⟨v,hv,h0,cover,π,base,fin,dom,red,pre,?_⟩
  intro W U' q E
  letI : Nonempty W := hw
  let F : MvPolynomial I K → Γ(X₀.left,W) := fun P =>
    (n6NoneTransport first).symm (e.app (U K i) (chartEquiv K i (specialize K i P)))
  refine ⟨first,hw,aff,inj,finite,pull,?_⟩
  refine n6HTFromDelta (I := I) (H := {j : Option (Fin g) // j ≠ none})
    X₀ first q E F pull ?_ data ?_
  · exact n6HTScalar X₀ π base none aff
  · letI := q.toAlgebra
    intro faithful finiteB m b w A hb hA
    obtain ⟨a,_,hdeg,bound⟩ := n6FixedTraceDegrees π b w A hb hA
    refine ⟨a,hdeg,?_⟩
    intro M P hp vec hvec
    have reps := n6HomogeneousInverseRepresentative X₀ e he i v hv h0 π pre first pull M P hp
    refine bound (F P) M vec hvec ?_
    intro j hj
    obtain ⟨u,hu⟩ := reps j hj
    exact ⟨u,hu⟩

#print axioms n6HomogeneousTraceExpansion
end
end Q484.Projection
