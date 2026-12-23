import JMapSevenN6OriginalTraceCoordinates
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

def n6DeltaPolynomial {K H : Type} [Field K] {m : ℕ}
    (C : Fin m → MvPolynomial H K) (n : ℕ) : MvPolynomial (H ⊕ (Fin m ⊕ Unit)) K :=
  (∑ i, MvPolynomial.rename (Sum.inl : H → H ⊕ (Fin m ⊕ Unit)) (C i) * MvPolynomial.X (.inr (.inl i))) *
    MvPolynomial.X (.inr (.inr ())) ^ (n+1)

private theorem n6DeltaEval {K H T S : Type} [Field K] [CommRing T] [CommRing S]
    [Algebra K S] {m : ℕ} (res : T →+* S) (E : MvPolynomial H K → T)
    (t : H → S) (b : Fin m → T) (δ : T) (u : S) (hu : res δ * u = 1)
    (he : ∀ p, MvPolynomial.aeval t p = res (E p))
    (C : Fin m → MvPolynomial H K) (n : ℕ) (s : S)
    (eq : res (∑ i, E (C i) * b i) = res (δ^(n+1)) * s) :
    let G := Sum.elim t (Sum.elim (fun i => res (b i)) (fun _ : Unit => u))
    MvPolynomial.aeval G (n6DeltaPolynomial C n) = s := by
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
  rw [map_mul, num, eq, map_pow, map_pow, MvPolynomial.aeval_X]
  change res δ ^ (n+1) * s * u ^ (n+1) = s
  rw [mul_right_comm, ← mul_pow, hu, one_pow, one_mul]

private theorem n6DeltaAeval {K H S : Type} [Field K] [CommRing S] [Algebra K S]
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

private theorem n6DeltaRes {K : Type} [Field K] (Y : Over (Spec (.of K)))
    {U V : Y.left.Opens} (h : V ≤ U) (a : K) :
    Y.left.presheaf.map (homOfLE h).op (algebraMap K Γ(Y.left,U) a) =
      algebraMap K Γ(Y.left,V) a := by
  have eq : ((Scheme.ΓSpecIso (.of K)).inv ≫ Y.hom.appLE ⊤ U (by simp)) ≫
      Y.left.presheaf.map (homOfLE h).op =
      (Scheme.ΓSpecIso (.of K)).inv ≫ Y.hom.appLE ⊤ V (by simp) := by
    rw [Category.assoc, Scheme.Hom.appLE_map]
  exact ConcreteCategory.congr_hom eq a

private theorem n6DeltaScalar {K I : Type} [Field K]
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

private theorem n6DeltaTransportScalar {K : Type} [Field K]
    (Y : Over (Spec (.of K))) {V W : Y.left.Opens} (h : V = W) (a : K) :
    n6NoneTransport h (algebraMap K Γ(Y.left,V) a) = algebraMap K Γ(Y.left,W) a := by
  subst W
  rfl

def N6OriginalDeltaOn {K H : Type} [Field K] (Y : Over (Spec (.of K))) {W U' : Y.left.Opens}
    [IsDomain Γ(Y.left,W)]
    (first : W = U') (q : (MvPolynomial H K) →+* Γ(Y.left,W)) (E : (MvPolynomial H K) → Γ(Y.left,U')) : Prop :=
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
      (∀ (V : Y.left.Opens) (J : Type) [Finite J] (s : J → Γ(Y.left,V)) (h : Y.left.basicOpen δ' ≤ V),
      let res' := Y.left.presheaf.map (homOfLE (Y.left.basicOpen_le δ')).op
      let val' := Y.left.presheaf.map (homOfLE h).op
      ∃ (n : ℕ) (y : J → Γ(Y.left,W)) (v : J → Fin m → (MvPolynomial H K)) (hW : Y.left.basicOpen δ ≤ V),
        let res := Y.left.presheaf.map (homOfLE (Y.left.basicOpen_le δ)).op
        let val := Y.left.presheaf.map (homOfLE hW).op
        let C := fun j i => ∑ k, A.adjugate i k * v j k
        q A.det ≠ 0 ∧ ∀ j,
          res (y j) = res (δ^n) * val (s j) ∧
          (∀ i, algebraMap (MvPolynomial H K) (FractionRing (MvPolynomial H K)) (v j i) =
            Algebra.trace (FractionRing (MvPolynomial H K)) (FractionRing Γ(Y.left,W))
              (b i * algebraMap Γ(Y.left,W) (FractionRing Γ(Y.left,W)) (y j))) ∧
          (∑ i, q (C j i) * w i) = δ * y j ∧
          res (∑ i, q (C j i) * w i) = res (δ^(n+1)) * val (s j) ∧
          (∀ i, τ (q (C j i)) = E (C j i)) ∧
          (∑ i, E (C j i) * τ (w i)) = δ' * τ (y j) ∧
          res' (τ (y j)) = res' (δ'^n) * val' (s j) ∧
          res' (∑ i, E (C j i) * τ (w i)) = res' (δ'^(n+1)) * val' (s j) ∧
          MvPolynomial.aeval G (n6DeltaPolynomial (C j) n) = val' (s j)) ∧
      Function.Surjective (MvPolynomial.aeval (R := K) G)

private theorem n6DeltaAppend {a b c d e f g h j : Prop}
    (x : a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h) (finish : h → j) :
    a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h ∧ j := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh⟩ := x
  exact ⟨ha,hb,hc,hd,he,hf,hg,hh,finish hh⟩

private theorem n6DeltaFinal {a b c d e f g h : Prop}
    (x : a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h) : h :=
  x.2.2.2.2.2.2.2

private theorem n6DeltaOnOfTrace {K H : Type} [Field K] (Y : Over (Spec (.of K))) {W U' : Y.left.Opens}
    [IsDomain Γ(Y.left,W)]
    (first : W = U') (q : (MvPolynomial H K) →+* Γ(Y.left,W)) (E : (MvPolynomial H K) → Γ(Y.left,U'))
    (pull : ∀ p, n6NoneTransport first (q p) = E p)
    (hc : ∀ a : K, E (MvPolynomial.C a) = algebraMap K Γ(Y.left,U') a)
    (data : N6OriginalTraceOn (X := Y.left) (W := W) (U' := U') first q E) :
    N6OriginalDeltaOn Y first q E := by
  subst U'
  have heq : E = ⇑q := funext fun p => (pull p).symm
  subst E
  letI := q.toAlgebra
  obtain ⟨faith,finite,m,b,w,A,δ,hw,hd,hA,hδ,hn,hE,hne,ho,common⟩ := data
  refine ⟨faith,finite,m,b,w,A,δ,?_⟩
  intro δ'
  refine ⟨hw,hd,hA,hδ,hn,hE,hne,ho,?_⟩
  intro D ρ t b'
  letI : Algebra K Γ(Y.left,D) := sectionAlgebra (A := Y) D
  have hunit : IsUnit (ρ δ') := Y.left.toRingedSpace.isUnit_res_basicOpen δ'
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp hunit
  refine ⟨u,hu,?_⟩
  intro G
  have he : ∀ p : MvPolynomial H K, MvPolynomial.aeval t p = ρ (q p) := by
    refine n6DeltaAeval (ρ.hom.comp q) t ?_ ?_
    · intro a
      change ρ (q (MvPolynomial.C a)) = _
      rw [hc]
      exact n6DeltaRes Y (Y.left.basicOpen_le δ') a
    · intro i
      rfl
  have evaluate (C : Fin m → MvPolynomial H K) (n : ℕ) (s : Γ(Y.left,D))
      (eq : ρ (∑ i, q (C i) * w i) = ρ (δ'^(n+1)) * s) :
      MvPolynomial.aeval (R := K) G (n6DeltaPolynomial C n) = s :=
    n6DeltaEval ρ.hom q t w δ' u hu he C n s eq
  constructor
  · intro V J inst s h res' val'
    obtain ⟨n,y,v,hW,hq,all⟩ := common V J s h
    refine ⟨n,y,v,hW,?_⟩
    intro res val C
    refine ⟨hq,fun j => ?_⟩
    exact n6DeltaAppend (all j) (evaluate (C j) n (val' (s j)))
  · intro z
    obtain ⟨n,y,v,hW,_,all⟩ := common D Unit (fun _ => z) le_rfl
    let C := fun i => ∑ k, A.adjugate i k * v () k
    refine ⟨n6DeltaPolynomial C n,evaluate C n z ?_⟩
    have last := n6DeltaFinal (all ())
    change ρ (∑ i, q (C i) * w i) =
      ρ (δ'^(n+1)) * Y.left.presheaf.map (𝟙 (Opposite.op D)) z at last
    rw [CategoryTheory.Functor.map_id] at last
    exact last

theorem n6OriginalDeltaGenerators {K I : Type} [Field K] [CharZero K] (g : ℕ)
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
          N6OriginalDeltaOn X₀ first q E := by
  obtain ⟨v,hv,h0,cover,π,base,fin,dom,red,pre,first,hw,aff,inj,finite,pull,data⟩ :=
    n6OriginalTraceCoordinates g X₀ proper dim e he i hit
  refine ⟨v,hv,h0,cover,π,base,fin,dom,red,pre,?_⟩
  intro W U' q E
  letI : Nonempty W := hw
  refine ⟨first,hw,aff,inj,finite,pull,n6DeltaOnOfTrace X₀ first q E pull ?_ data⟩
  intro a
  refine (pull (MvPolynomial.C a)).symm.trans ?_
  exact (congrArg (n6NoneTransport first) (n6DeltaScalar X₀ π base none aff a)).trans
    (n6DeltaTransportScalar X₀ first a)

#print axioms n6OriginalDeltaGenerators
end
end Q484.Projection
