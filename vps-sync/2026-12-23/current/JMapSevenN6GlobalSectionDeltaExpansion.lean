import JMapSevenN6AllSectionTraceDegrees
import JMapSevenN6OriginalDeltaGenerators
import Q484.Projection.ProjectiveChartConstants

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Projection
open ProjectiveChart Veronese N6Power
noncomputable section
open scoped Classical
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.weightedGradedAlgebra sectionAlgebra
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096

private theorem n6GlobalDeltaRestrict {K : Type} [Field K] (Y : Over (Spec (.of K)))
    {V D : Y.left.Opens} (h : D ≤ V) (a : K) :
    Y.left.presheaf.map (homOfLE h).op (algebraMap K Γ(Y.left,V) a) =
      algebraMap K Γ(Y.left,D) a := by
  have compat : ((Scheme.ΓSpecIso (.of K)).inv ≫ Y.hom.appLE ⊤ V (by simp)) ≫
      Y.left.presheaf.map (homOfLE h).op =
      (Scheme.ΓSpecIso (.of K)).inv ≫ Y.hom.appLE ⊤ D (by simp) := by
    rw [Category.assoc, Scheme.Hom.appLE_map]
  exact ConcreteCategory.congr_hom compat a

private theorem n6GlobalDeltaScalar {K I : Type} [Field K]
    (Y : Over (Spec (.of K))) (π : Y.left ⟶ space I K)
    (base : π ≫ projection I K = Y.hom) (i : I) (aff : IsAffineOpen (π ⁻¹ᵁ U K i))
    (a : K) : π.app (U K i) (chartEquiv K i (MvPolynomial.C a)) =
      algebraMap K Γ(Y.left,π ⁻¹ᵁ U K i) a := by
  have sq := IsAffineOpen.SpecMap_appLE_fromSpec π (affine_U K i) aff le_rfl
  rw [Scheme.Hom.appLE_eq_app] at sq
  have leg : CommRingCat.ofHom ((chartEquiv K i).toRingHom.comp MvPolynomial.C) ≫ π.app (U K i) =
      CommRingCat.ofHom (algebraMap K Γ(Y.left,π ⁻¹ᵁ U K i)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← chart_projection, ← Category.assoc (affine_U K i).isoSpec.inv]
    change Spec.map (π.app (U K i)) ≫ (affine_U K i).fromSpec ≫ projection I K = _
    rw [← Category.assoc (Spec.map (π.app (U K i))), sq, Category.assoc, base]
    exact sectionAlgebra_fromSpec (A := Y) _ aff
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom leg) a

private theorem n6GlobalDeltaConstants {K I : Type} [Field K]
    (Y : Over (Spec (.of K))) (π : Y.left ⟶ space I K)
    (base : π ≫ projection I K = Y.hom) (i : I) (aff : IsAffineOpen (π ⁻¹ᵁ U K i))
    (D : Y.left.Opens) (hD : D ≤ π ⁻¹ᵁ U K i) (a : K) :
    Y.left.presheaf.map (homOfLE hD).op (π.app (U K i) (chartEquiv K i (MvPolynomial.C a))) =
      algebraMap K Γ(Y.left,D) a := by
  rw [n6GlobalDeltaScalar Y π base i aff a]
  exact n6GlobalDeltaRestrict Y hD a

private theorem n6GlobalDeltaEval {K H B S : Type} [Field K] [CommRing B] [CommRing S]
    [Algebra K S] (q : MvPolynomial H K →+* B) (ρ : B →+* S)
    (hc : ∀ a, ρ (q (MvPolynomial.C a)) = algebraMap K S a)
    {m : ℕ} (w : Fin m → B) (δ x : B) (u : S) (hu : ρ δ * u = 1)
    (C : Fin m → MvPolynomial H K) (h : (∑ i, q (C i) * w i) = δ * x) :
    let t := fun k => ρ (q (MvPolynomial.X k))
    let G := Sum.elim t (Sum.elim (fun i => ρ (w i)) (fun _ : Unit => u))
    MvPolynomial.aeval G (n6DeltaPolynomial C 0) = ρ x := by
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
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,MvPolynomial.aeval_rename,MvPolynomial.aeval_X,map_mul]
    exact congrArg (fun y => y * ρ (w i)) (DFunLike.congr_fun ev (C i))
  unfold n6DeltaPolynomial
  rw [pow_one,map_mul,num,h,map_mul,MvPolynomial.aeval_X]
  change ρ δ * ρ x * u = ρ x
  rw [mul_right_comm,hu,one_mul]

private theorem n6GlobalDeltaDegree {K H : Type} [Field K] {m d : ℕ}
    (C : Fin m → MvPolynomial H K) (h : ∀ i, (C i).totalDegree ≤ d) :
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
  exact Nat.add_le_add_right ((MvPolynomial.totalDegree_rename_le _ _).trans (h i)) _

theorem n6GlobalSectionDeltaExpansion {g : ℕ} {K : Type} [Field K] [CharZero K]
    (Y : Over (Spec (.of K))) [IsIntegral Y.left] (π : Y.left ⟶ space (Option (Fin g)) K)
    [IsFinite π] [IsDominant π] [IsReduced (space (Option (Fin g)) K)]
    [Nonempty (π ⁻¹ᵁ U K (none : Option (Fin g)))]
    (base : π ≫ projection (Option (Fin g)) K = Y.hom)
    (L : Y.left.Modules) (t : Option (Fin g) → Γ(L,⊤)) :
    let i : Option (Fin g) := none
    let W := fun j : Option (Fin g) => π ⁻¹ᵁ U K j
    let r := fun j => π.app (U K j) (sectionEquiv K j (ratio K j i))
    let q := (π.app (U K i)).hom.comp (chartEquiv K i).toRingHom
    ∀ hw : ∀ j, W j ≤ n6SectionStalkOpen L (t j),
    (∀ j, r j • n6SectionValue L (t j) (W j) = n6SectionValue L (t i) (W j)) →
    letI := q.toAlgebra
    ∃ (_ : FaithfulSMul (poly K i) Γ(Y.left,W i)) (_ : Module.Finite (poly K i) Γ(Y.left,W i))
      (m : ℕ) (b : Module.Basis (Fin m) (frac K i) (FractionRing Γ(Y.left,W i)))
      (w : Fin m → Γ(Y.left,W i)) (A : Matrix (Fin m) (Fin m) (poly K i))
      (δ : Γ(Y.left,W i)) (a : ℕ),
      (∀ l, algebraMap Γ(Y.left,W i) (FractionRing Γ(Y.left,W i)) (w l) = b l) ∧
      A.det ≠ 0 ∧ (toFrac K i).mapMatrix A = Algebra.traceMatrix (frac K i) b ∧
      q A.det = δ ∧ δ ≠ 0 ∧ (∀ l k, (A l k).totalDegree ≤ 2*a) ∧
      let D := Y.left.basicOpen δ
      let ρ := (Y.left.presheaf.map (homOfLE (Y.left.basicOpen_le δ)).op).hom
      (∀ c : K, ρ (q (MvPolynomial.C c)) = algebraMap K Γ(Y.left,D) c) ∧
      ∃ u : Γ(Y.left,D), ρ δ * u = 1 ∧
        let G := Sum.elim (fun k => ρ (q (MvPolynomial.X k)))
          (Sum.elim (fun l => ρ (w l)) (fun _ : Unit => u))
        ∀ (M : ℕ) (s : Γ(tensorPower L M,⊤)),
          let x := n6SectionQuotient L (t i) M (W i) (hw i)
            (n6SectionValue (tensorPower L M) s (W i))
          ∃ C : Fin m → poly K i,
            (∑ l, q (C l) * w l) = δ * x ∧
            (∀ l, (C l).totalDegree ≤ (m-1)*(2*a)+M+a) ∧
            MvPolynomial.aeval G (n6DeltaPolynomial C 0) = ρ x ∧
            (n6DeltaPolynomial C 0).totalDegree ≤ (m-1)*(2*a)+M+a+2 := by
  intro i W r q hw hr
  letI := q.toAlgebra
  obtain ⟨faith,finite,m,b,w,A,δ,a,hb,hd,hA,hδ,hn,deg,trace⟩ :=
    n6AllSectionTraceDegrees π L t hw hr
  refine ⟨faith,finite,m,b,w,A,δ,a,hb,hd,hA,hδ,hn,deg,?_⟩
  intro D ρ
  have aff : IsAffineOpen (W i) := (n6ProjectionTraceDenominator π).1
  have hc : ∀ c : K, ρ (q (MvPolynomial.C c)) = algebraMap K Γ(Y.left,D) c :=
    n6GlobalDeltaConstants Y π base i aff D (Y.left.basicOpen_le δ)
  have unit : IsUnit (ρ δ) := Y.left.toRingedSpace.isUnit_res_basicOpen δ
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp unit
  refine ⟨hc,u,hu,?_⟩
  intro G M s x
  obtain ⟨v,_,_,eq,bound⟩ := trace M s
  let C := fun l => ∑ k, A.adjugate l k * v k
  exact ⟨C,eq,bound,n6GlobalDeltaEval q ρ hc w δ x u hu C eq,
    n6GlobalDeltaDegree C bound⟩

#print axioms n6GlobalSectionDeltaExpansion
end
end Q484.Projection
