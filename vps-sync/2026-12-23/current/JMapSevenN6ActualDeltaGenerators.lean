import JMapSevenN6ActualSectionProjection
import JMapSevenN6DenTraceCommon
import JMapSevenN6OriginalDeltaLocalization

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Projection
noncomputable section
open scoped Classical
attribute [local instance] FractionRing.liftAlgebra sectionAlgebra
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096

private theorem n6ActualSingleTrace {X : Scheme.{0}} {W : X.Opens}
    (hW : IsAffineOpen W) {R : Type} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CharZero R] [IsDomain Γ(X,W)]
    [Algebra R Γ(X,W)] [FaithfulSMul R Γ(X,W)] [Module.Finite R Γ(X,W)]
    {m : ℕ} (b : Module.Basis (Fin m) (FractionRing R) (FractionRing Γ(X,W)))
    (w : Fin m → Γ(X,W)) (A : Matrix (Fin m) (Fin m) R) (δ : Γ(X,W))
    (hw : ∀ i, algebraMap Γ(X,W) (FractionRing Γ(X,W)) (w i) = b i)
    (hA : (algebraMap R (FractionRing R)).mapMatrix A = Algebra.traceMatrix (FractionRing R) b)
    (hδ : algebraMap R Γ(X,W) A.det = δ) (hne : δ ≠ 0)
    (z : Γ(X,X.basicOpen δ)) :
    let ρ := (X.presheaf.map (homOfLE (X.basicOpen_le δ)).op).hom
    ∃ (n : ℕ) (C : Fin m → R),
      ρ (∑ i, algebraMap R Γ(X,W) (C i) * w i) = ρ (δ^(n+1)) * z := by
  intro ρ
  obtain ⟨tower₁,tower₂,dim⟩ := fractionTower R Γ(X,W)
  have sep : Algebra.IsSeparable (FractionRing R) (FractionRing Γ(X,W)) := by
    infer_instance
  obtain ⟨n,y,v,_,all⟩ := n6DenTraceCommon (R := R) (K := FractionRing R)
    (L := FractionRing Γ(X,W)) (V := X.basicOpen δ) hW b w hw A hA δ hδ hne
    le_rfl (fun _ : Unit => z)
  let C := fun i => ∑ k, A.adjugate i k * v () k
  refine ⟨n,C,?_⟩
  have last := (all ()).2.2.2
  change ρ (∑ i, algebraMap R Γ(X,W) (C i) * w i) =
    ρ (δ^(n+1)) * X.presheaf.map (𝟙 (Opposite.op (X.basicOpen δ))) z at last
  rw [CategoryTheory.Functor.map_id] at last
  exact last

private theorem n6ActualEvaluate {K H B S : Type} [Field K] [CommRing B] [CommRing S]
    [Algebra K S] (q : MvPolynomial H K →+* B) (ρ : B →+* S)
    (hc : ∀ a, ρ (q (MvPolynomial.C a)) = algebraMap K S a)
    {m : ℕ} (w : Fin m → B) (δ : B) (u : S) (hu : ρ δ * u = 1)
    (n : ℕ) (C : Fin m → MvPolynomial H K) (z : S)
    (h : ρ (∑ i, q (C i) * w i) = ρ (δ^(n+1)) * z) :
    let t := fun k => ρ (q (MvPolynomial.X k))
    let G := Sum.elim t (Sum.elim (fun i => ρ (w i)) (fun _ : Unit => u))
    MvPolynomial.aeval G (n6DeltaPolynomial C n) = z := by
  intro t G
  have ev : (MvPolynomial.aeval (R := K) t).toRingHom = ρ.comp q := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact (MvPolynomial.aeval_C t a).trans (hc a).symm
    · exact fun k => MvPolynomial.aeval_X (R := K) t k
  have num : MvPolynomial.aeval G
      (∑ i, MvPolynomial.rename (Sum.inl : H → H ⊕ (Fin m ⊕ Unit)) (C i) *
        MvPolynomial.X (.inr (.inl i))) = ρ (∑ i, q (C i) * w i) := by
    rw [map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,MvPolynomial.aeval_rename,MvPolynomial.aeval_X,map_mul]
    exact congrArg (fun y => y * ρ (w i)) (DFunLike.congr_fun ev (C i))
  unfold n6DeltaPolynomial
  rw [map_mul,num,h,map_pow,map_pow,MvPolynomial.aeval_X]
  change ρ δ ^ (n+1) * z * u ^ (n+1) = z
  rw [mul_right_comm,← mul_pow,hu,one_pow,one_mul]

/-- Keep every witness from the chosen projection, including the inverse on D. -/
theorem n6ActualDeltaGenerators {K H : Type} [Field K] [CharZero K]
    (Y : Over (Spec (.of K))) {W : Y.left.Opens} (hW : IsAffineOpen W)
    [IsDomain Γ(Y.left,W)] (q : MvPolynomial H K →+* Γ(Y.left,W)) :
    letI := q.toAlgebra
    ∀ (_ : FaithfulSMul (MvPolynomial H K) Γ(Y.left,W))
      (_ : Module.Finite (MvPolynomial H K) Γ(Y.left,W)) {m : ℕ}
      (b : Module.Basis (Fin m) (FractionRing (MvPolynomial H K)) (FractionRing Γ(Y.left,W)))
      (w : Fin m → Γ(Y.left,W)) (A : Matrix (Fin m) (Fin m) (MvPolynomial H K))
      (δ : Γ(Y.left,W)),
    (∀ i, algebraMap Γ(Y.left,W) (FractionRing Γ(Y.left,W)) (w i) = b i) →
    (algebraMap (MvPolynomial H K) (FractionRing (MvPolynomial H K))).mapMatrix A =
      Algebra.traceMatrix (FractionRing (MvPolynomial H K)) b →
    q A.det = δ → δ ≠ 0 →
    let D := Y.left.basicOpen δ
    let ρ := (Y.left.presheaf.map (homOfLE (Y.left.basicOpen_le δ)).op).hom
    (∀ a, ρ (q (MvPolynomial.C a)) = algebraMap K Γ(Y.left,D) a) →
    ∀ u : Γ(Y.left,D), ρ δ * u = 1 →
    let t := fun k : H => q (MvPolynomial.X k)
    let G := Sum.elim (fun k => ρ (t k)) (Sum.elim (fun i => ρ (w i)) (fun _ : Unit => u))
    Function.Surjective (MvPolynomial.aeval (R := K) G) ∧
    let incB := algebraMap Γ(Y.left,W) (Localization.Away δ)
    letI := (incB.comp (algebraMap K Γ(Y.left,W))).toAlgebra
    let z : Localization.Away δ := IsLocalization.Away.invSelf δ
    let F := Sum.elim (fun i => incB (t i)) (Sum.elim (fun j => incB (w j)) (fun _ : Unit => z))
    ∃ θ : Γ(Y.left,D) ≃ₐ[K] Localization.Away δ,
      (∀ r, θ (ρ r) = incB r) ∧
      (∀ i, θ (G (.inl i)) = incB (t i)) ∧
      (∀ j, θ (G (.inr (.inl j))) = incB (w j)) ∧
      θ (G (.inr (.inr ()))) = z ∧
      (∀ i, θ (G i) = F i) ∧
      Function.Surjective (MvPolynomial.aeval (R := K) F) := by
  letI := q.toAlgebra
  refine fun faith finite {m} b w A δ hw hA hδ hne => ?_
  intro D ρ hc u hu t G
  have surj : Function.Surjective (MvPolynomial.aeval (R := K) G) := by
    intro s
    have normal : IsIntegrallyClosed (MvPolynomial H K) :=
      UniqueFactorizationMonoid.instIsIntegrallyClosed
    obtain ⟨n,C,eq⟩ := n6ActualSingleTrace (R := MvPolynomial H K)
      hW b w A δ hw hA hδ hne s
    exact ⟨n6DeltaPolynomial C n,n6ActualEvaluate q ρ hc w δ u hu n C s eq⟩
  exact ⟨surj,n6OriginalDeltaLocalization Y hW δ t w u hu surj⟩

#print axioms n6ActualDeltaGenerators
end
end Q484.Projection
