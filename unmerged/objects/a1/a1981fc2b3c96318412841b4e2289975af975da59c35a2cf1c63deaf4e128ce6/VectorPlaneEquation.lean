import Q484.HeightFull.VectorOriginTopGen
import Q484.HeightFull.VectorOpenField
import Q484.HeightFull.VectorOpenRatioEq
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem vectorPlaneSeparate {K R : Type} [Field K] [Algebra K ℂ] [CommRing R]
    [Algebra K R] [IsReduced R] [Algebra.FiniteType K R] {f g : R}
    (h : ∀ v : R →ₐ[K] ℂ, v f = v g) : f = g := by
  letI : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := K)
  have hn : f - g ∈ (⊥ : Ideal R).radical := by
    rw [Ideal.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro m ⟨_, hm⟩
    letI : m.IsMaximal := hm
    letI : Field (R ⧸ m) := Ideal.Quotient.field m
    letI : Module.Finite K (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing K _
    let φ : (R ⧸ m) →ₐ[K] ℂ := IsAlgClosed.lift
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply φ.injective
    rw [map_zero]
    change (φ.comp (Ideal.Quotient.mkₐ K m)) (f - g) = 0
    rw [map_sub,h _,sub_self]
  exact sub_eq_zero.mp (IsReduced.eq_zero _ (show IsNilpotent (f - g) from hn))

theorem vectorPlaneEval {K : Type} [Field K] [Algebra K ℂ]
    (T : Over (Spec (.of K))) [IsAffine T.left] :
    letI := vectorOpenAlgebra T
    ∀ v : Γ(T.left,⊤) →ₐ[K] ℂ, ∃ x : Over.mk (fieldSpecMap K ℂ) ⟶ T,
      ∀ a, ev x a = v a := by
  letI := vectorOpenAlgebra T
  intro v
  let f := Spec.map (CommRingCat.ofHom v.toRingHom) ≫ inv T.left.toSpecΓ
  have ef : f ≫ T.left.toSpecΓ = Spec.map (CommRingCat.ofHom v.toRingHom) := by
    simp [f]
  have hf : (Scheme.ΓSpecIso Γ(T.left,⊤)).inv ≫ T.left.toSpecΓ.appTop ≫ f.appTop =
      CommRingCat.ofHom v.toRingHom ≫ (Scheme.ΓSpecIso (.of ℂ)).inv := by
    rw [← Scheme.Hom.comp_appTop,ef,Scheme.ΓSpecIso_inv_naturality]
    rfl
  rw [Scheme.toSpecΓ_appTop,← Category.assoc,Iso.inv_hom_id,Category.id_comp] at hf
  have hb : f ≫ T.hom = fieldSpecMap K ℂ := by
    apply (cancel_mono (Spec (.of K)).toSpecΓ).mp
    rw [Scheme.toSpecΓ_naturality,Scheme.toSpecΓ_naturality]
    have he : (f ≫ T.hom).appTop = (fieldSpecMap K ℂ).appTop := by
      apply (cancel_epi (Scheme.ΓSpecIso (.of K)).inv).mp
      rw [Scheme.Hom.comp_appTop,hf,fieldSpecMap,← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K ℂ))]
      rw [← Category.assoc,← Category.assoc]
      congr 1
      ext k
      exact v.commutes k
    rw [he]
  refine ⟨Over.homMk f hb,fun a => ?_⟩
  change (Scheme.ΓSpecIso (.of ℂ)).hom (f.appTop a) = v a
  rw [hf]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℂ)).inv_hom_id (v a)

end Q484.HeightFull

