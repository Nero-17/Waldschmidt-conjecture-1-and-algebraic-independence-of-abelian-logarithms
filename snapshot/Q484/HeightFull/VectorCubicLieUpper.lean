import Q484.HeightFull.VectorPlaneEquation
import Q484.HeightFull.VectorCubicOrigin
import Q484.HeightFull.VectorCubicLieLower
import Q484.Curve.StollChart
import Q484.HeightFull.VectorCubicClassical
import Q484.Local.SectionTangent
import Q484.Geometry.AffineEval
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm sectionAlgebra
set_option maxHeartbeats 900000
variable {K : Type} [Field K]

theorem vectorCubicLieUpper (A : Over (Spec (.of K))) (e : fieldSource K ⟶ A)
    (U : A.left.Opens) (hU : IsAffineOpen U) (he : pointSupport A e ∈ U)
    (s w h : Γ(A.left,U)) (gen : Algebra.adjoin K ({s,w} : Set Γ(A.left,U)) = ⊤)
    (eq : w*h = s^3)
    (zero : Lie.augmentation A e (A.left.presheaf.germ U (pointSupport A e) he w) = 0)
    (one : Lie.augmentation A e (A.left.presheaf.germ U (pointSupport A e) he h) = 1) :
    Module.finrank K (lieSpace A e) ≤ 1 := by
  let x : U := ⟨pointSupport A e,he⟩
  letI : Algebra Γ(A.left,U) (Lie.localRing A e) :=
    TopCat.Presheaf.algebra_section_stalk A.left.presheaf x
  let M := (hU.primeIdealOf x).asIdeal.primeCompl
  letI : IsLocalization M (Lie.localRing A e) := hU.isLocalization_stalk x
  let g : Γ(A.left,U) →ₐ[K] Lie.localRing A e :=
    { (algebraMap Γ(A.left,U) (Lie.localRing A e)) with
      commutes' := by
        intro a
        have hh : A.hom.appLE ⊤ U (by simp) ≫ A.left.presheaf.germ U (pointSupport A e) he =
            A.hom.appTop ≫ A.left.presheaf.germ ⊤ (pointSupport A e) trivial := by
          simp only [Scheme.Hom.appLE,Category.assoc,TopCat.Presheaf.germ_res]
          rfl
        exact congrArg (fun u : Γ(Spec (.of K), ⊤) ⟶ Lie.localRing A e =>
          u ((Scheme.ΓSpecIso (.of K)).inv a)) hh }
  change Lie.augmentation A e (g w) = 0 at zero
  change Lie.augmentation A e (g h) = 1 at one
  let ev : lieSpace A e →ₗ[K] K :=
    { toFun := fun D => Lie.eval A e D (g s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective ev := by
    intro D E heq
    change Derivation K (Lie.localRing A e) K at D E
    change D (g s) = E (g s) at heq
    have hw : D (g w) = E (g w) := by
      have hg := congrArg g eq
      rw [map_mul,map_pow] at hg
      have ha : g s ^ 3 ∈ Algebra.adjoin K ({g s} : Set (Lie.localRing A e)) :=
        pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _
      have hd := Derivation.eqOn_adjoin (show Set.EqOn D E {g s} by
        intro y hy
        rw [Set.mem_singleton_iff.mp hy,heq]) ha
      rw [← hg,D.leibniz,E.leibniz] at hd
      change Lie.augmentation A e (g w) * _ + Lie.augmentation A e (g h) * _ =
        Lie.augmentation A e (g w) * _ + Lie.augmentation A e (g h) * _ at hd
      simpa only [zero,one,zero_mul,one_mul,zero_add] using hd
    have same (r : Γ(A.left,U)) : D (g r) = E (g r) := by
      have hm : r ∈ Algebra.adjoin K ({s,w} : Set Γ(A.left,U)) := by rw [gen]; trivial
      apply Derivation.eqOn_adjoin (s := g '' ({s,w} : Set Γ(A.left,U)))
      · rintro _ ⟨a,ha,rfl⟩
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
        rcases ha with rfl|rfl
        · exact heq
        · exact hw
      · rw [← AlgHom.map_adjoin]
        exact ⟨r,hm,rfl⟩
    apply Derivation.ext
    intro y
    obtain ⟨⟨r,m⟩,hr⟩ := IsLocalization.surj M y
    change y * g m = g r at hr
    have hd := same r
    rw [← hr,D.leibniz,E.leibniz,same m] at hd
    obtain ⟨v,hv⟩ := IsLocalization.map_units (Lie.localRing A e) m
    change (v : Lie.localRing A e) = g m at hv
    rw [← hv] at hd
    simpa only [← mul_smul,Units.inv_mul,one_smul] using
      congrArg (fun z : K => (↑(v⁻¹) : Lie.localRing A e) • z) (add_left_cancel hd)
  simpa using LinearMap.finrank_le_finrank_of_injective inj

#print axioms vectorCubicLieUpper
open Q484.Local Q484.Projection.ProjectiveChart Q484.AddChange Q484.Main Q484.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem vectorCubicLieAtInfinity [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (a b : K) (image : Set.range e = ↑(vectorCubicSet a b))
    (ho : pointSupport A.variety A.origin ∈ e ⁻¹ᵁ U K 1)
    (hz : pointSupport A.variety A.origin ∉ e ⁻¹ᵁ U K 2) :
    Module.finrank K (lieSpace A.variety A.origin) ≤ 1 := by
  let O := e ⁻¹ᵁ U K 1
  letI : Algebra K Γ(O.toScheme,⊤) := vectorOpenAlgebra (vectorOpen A O)
  have hc : CommRingCat.ofHom (algebraMap K Γ(A.variety.left,O)) ≫ O.topIso.inv =
      (Scheme.ΓSpecIso (.of K)).inv ≫ (vectorOpen A O).hom.appTop := by
    have hv : O.topIso.inv = O.ι.appLE O ⊤ O.ι_preimage_self.ge := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      congr 1
    change ((Scheme.ΓSpecIso (.of K)).inv ≫ A.variety.hom.appLE ⊤ O (by simp)) ≫
      O.topIso.inv = _ 
    rw [hv,Category.assoc,Scheme.Hom.appLE_comp_appLE]
    exact congrArg (fun f => (Scheme.ΓSpecIso (.of K)).inv ≫ f)
      (Scheme.Hom.appLE_eq_app (O.ι ≫ A.variety.hom) (U := ⊤))
  let l : Γ(A.variety.left,O) →ₐ[K] Γ(O.toScheme,⊤) :=
    { O.topIso.inv.hom with commutes' := fun k => ConcreteCategory.congr_hom hc k }
  have inj : Function.Injective l := Function.LeftInverse.injective
    (show Function.LeftInverse O.topIso.hom l from fun x => ConcreteCategory.congr_hom O.topIso.inv_hom_id x)
  let s := -hyperplaneEq e 1 0
  let w := -hyperplaneEq e 1 2
  let h := 1 - algebraMap K Γ(A.variety.left,O) a * s * w - algebraMap K Γ(A.variety.left,O) b * w^2
  have zero : Lie.augmentation A.variety A.origin
      (A.variety.left.presheaf.germ O (pointSupport A.variety A.origin) ho w) = 0 := by
    unfold w
    rw [map_neg,map_neg,neg_eq_zero,stoll_augmentation_section]
    by_contra hn
    have hm := (eval_nonzero (L := K) A.origin.left _ ho).mp hn
    rw [hyperplane_basicOpen] at hm
    exact hz hm.2
  refine vectorCubicLieUpper A.variety A.origin O (hyperplane_affine e 1) ho s w h ?_ ?_ zero ?_
  · have gen := vectorOriginTopGen A e he
    have hm : Algebra.adjoin K ({l s,l w} : Set Γ(O.toScheme,⊤)) = ⊤ := by
      unfold s w
      rw [map_neg,map_neg]
      exact gen
    apply top_unique
    intro r _
    have hr : l r ∈ Algebra.adjoin K (l '' ({s,w} : Set Γ(A.variety.left,O))) := by
      rw [Set.image_insert_eq,Set.image_singleton,hm]
      trivial
    rw [← AlgHom.map_adjoin] at hr
    obtain ⟨x,hx,heq⟩ := hr
    exact inj heq ▸ hx
  · apply inj
    unfold h s w
    simp only [map_mul,map_sub,map_pow,map_neg,map_one,AlgHom.commutes]
    apply vectorPlaneEquation e he a b
    intro y hy
    have hv := vectorCubicValue (A := A) (F := ℂ) e he a b image y 1 hy
    have hd : pivotRatios e 1 y hy 1 = 1 := by
      unfold pivotRatios
      rw [ratio_diag,map_one,map_one,map_one]
    simp only [vectorCubicForm,map_sub,map_mul,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_C,hd] at hv
    dsimp only
    linear_combination -hv
  · unfold h
    simp only [map_sub,map_one,map_mul,map_pow,zero,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,sub_zero]

#print axioms vectorCubicLieAtInfinity
end Q484.HeightFull
