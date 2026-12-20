import Q484.Geometry.AbelianTopology
import Q484.Geometry.Galois
import Q484.Geometry.ClosedPoint
import Q484.Geometry.ClosedDense
namespace Q484.HeightFull.ProductBase
open CategoryTheory AlgebraicGeometry TopologicalSpace
variable {F : Type} [Field F]
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
noncomputable section

variable (A : AbelianVariety F) (K : Type) [Field K] [Algebra F K]

def baseLift (x : A.pointsOver K) : Spec (.of K) ⟶
    pullback A.variety.hom (fieldSpecMap F K) :=
  pullback.lift x.toMul.left (𝟙 _) (by rw [Over.w, Category.id_comp]; rfl)

@[simp] theorem baseLift_fst (x : A.pointsOver K) :
    baseLift A K x ≫ pullback.fst _ _ = x.toMul.left := by
  simp only [baseLift, pullback.lift_fst]

@[simp] theorem baseLift_snd (x : A.pointsOver K) :
    baseLift A K x ≫ pullback.snd _ _ = 𝟙 _ := by
  simp only [baseLift, pullback.lift_snd]

def baseSupport (x : A.pointsOver K) :
    (pullback A.variety.hom (fieldSpecMap F K) : Scheme) :=
  baseLift A K x (⊥ : PrimeSpectrum K)

def baseTopology : TopologicalSpace (A.pointsOver K) :=
  TopologicalSpace.induced (baseSupport A K) inferInstance

theorem base_continuous (f : A.pointsOver K → A.pointsOver K)
    (g : pullback A.variety.hom (fieldSpecMap F K) ⟶
      pullback A.variety.hom (fieldSpecMap F K))
    (h : ∀ x, baseSupport A K (f x) = g (baseSupport A K x)) :
    letI := baseTopology A K
    Continuous f := by
  letI := baseTopology A K
  have hi : Topology.IsInducing (baseSupport A K) := ⟨rfl⟩
  apply hi.continuous_iff.mpr
  have he : baseSupport A K ∘ f = g ∘ baseSupport A K := funext h
  rw [he]
  exact g.continuous.comp hi.continuous

end
end Q484.HeightFull.ProductBase


namespace Q484.HeightFull.ProductBase
open CategoryTheory AlgebraicGeometry TopologicalSpace
variable {F : Type} [Field F]
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
noncomputable section
variable (A : AbelianVariety F) (K : Type) [Field K] [Algebra F K]

abbrev baseOver : Over (Spec (.of F)) :=
  Over.mk (pullback.snd A.variety.hom (fieldSpecMap F K) ≫ fieldSpecMap F K)

def baseUniversal : schemePoints A.variety (baseOver A K) :=
  Additive.ofMul (Over.homMk (pullback.fst _ _) pullback.condition)

def baseSecond : baseOver A K ⟶ Over.mk (fieldSpecMap F K) :=
  Over.homMk (pullback.snd _ _) rfl

def baseSection (x : A.pointsOver K) : Over.mk (fieldSpecMap F K) ⟶ baseOver A K :=
  Over.homMk (baseLift A K x) (by
    change baseLift A K x ≫ pullback.snd _ _ ≫ fieldSpecMap F K = fieldSpecMap F K
    rw [← Category.assoc, baseLift_snd, Category.id_comp])

theorem baseUniversal_apply (x : A.pointsOver K) :
    restrictPoints A.variety (baseSection A K x) (baseUniversal A K) = x := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact baseLift_fst A K x

theorem baseConstant_apply (a x : A.pointsOver K) :
    restrictPoints A.variety (baseSection A K x)
      (restrictPoints A.variety (baseSecond A K) a) = a := by
  have h : baseSection A K x ≫ baseSecond A K = 𝟙 _ := by
    apply Over.OverMorphism.ext
    exact baseLift_snd A K x
  change Additive.ofMul (baseSection A K x ≫ baseSecond A K ≫ a.toMul) = a
  rw [← Category.assoc, h, Category.id_comp]
  rfl

theorem base_evaluation_continuous (u : schemePoints A.variety (baseOver A K)) :
    letI := baseTopology A K
    Continuous (fun x => restrictPoints A.variety (baseSection A K x) u) := by
  let g := pullback.lift u.toMul.left (pullback.snd A.variety.hom (fieldSpecMap F K))
    (Over.w u.toMul)
  apply base_continuous A K _ g
  intro x
  have he : baseLift A K (restrictPoints A.variety (baseSection A K x) u) =
      baseLift A K x ≫ g := by
    apply pullback.hom_ext
    · rw [baseLift_fst, Category.assoc, show g ≫ pullback.fst _ _ = u.toMul.left from
        pullback.lift_fst _ _ _]
      rfl
    · simp only [g, Category.assoc, pullback.lift_snd, baseLift_snd]
  unfold baseSupport
  rw [he]
  rfl

theorem base_translate (a : A.pointsOver K) :
    letI := baseTopology A K
    Continuous (fun x : A.pointsOver K => a + x) := by
  letI := baseTopology A K
  have h := base_evaluation_continuous A K
    (restrictPoints A.variety (baseSecond A K) a + baseUniversal A K)
  simpa only [map_add, baseConstant_apply, baseUniversal_apply] using h

theorem base_neg :
    letI := baseTopology A K
    Continuous (fun x : A.pointsOver K => -x) := by
  letI := baseTopology A K
  have h := base_evaluation_continuous A K (-baseUniversal A K)
  simpa only [map_neg, baseUniversal_apply] using h

end
end Q484.HeightFull.ProductBase

namespace Q484.HeightFull.ProductBase
open CategoryTheory AlgebraicGeometry TopologicalSpace
variable {F : Type} [Field F]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

noncomputable section
variable (A : AbelianVariety F) (K : Type) [Field K] [Algebra F K]

def baseGaloisMap (σ : K ≃ₐ[F] K) :
    pullback A.variety.hom (fieldSpecMap F K) ⟶
      pullback A.variety.hom (fieldSpecMap F K) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (galoisArrow σ⁻¹).left) (by
    have hw : (galoisArrow σ⁻¹).left ≫ fieldSpecMap F K = fieldSpecMap F K :=
      Over.w (galoisArrow σ⁻¹)
    rw [Category.assoc, hw, pullback.condition])

theorem baseLift_galois (σ : K ≃ₐ[F] K) (x : A.pointsOver K) :
    baseLift A K (σ • x) = (galoisArrow σ).left ≫ baseLift A K x ≫ baseGaloisMap A K σ := by
  have hi : (galoisArrow σ).left ≫ (galoisArrow σ⁻¹).left = 𝟙 (Spec (.of K)) := by
    change (galoisArrow σ ≫ galoisArrow σ⁻¹).left = _
    rw [← galoisArrow_mul, mul_inv_cancel, galoisArrow_one]
    rfl
  apply pullback.hom_ext
  · simp only [baseLift, baseGaloisMap, Category.assoc, pullback.lift_fst]
    rfl
  · simp only [baseLift, baseGaloisMap, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc]
    exact hi.symm.trans (congrArg (fun f => (galoisArrow σ).left ≫ f)
      (Category.id_comp (galoisArrow σ⁻¹).left).symm)

theorem base_galois_continuous (σ : K ≃ₐ[F] K) :
    letI := baseTopology A K
    Continuous (fun x : A.pointsOver K => σ • x) := by
  apply base_continuous A K _ (baseGaloisMap A K σ)
  intro x
  unfold baseSupport
  rw [baseLift_galois]
  have he : (galoisArrow σ).left (⊥ : PrimeSpectrum K) = (⊥ : PrimeSpectrum K) :=
    Subsingleton.elim (α := PrimeSpectrum K) _ _
  exact congrArg (fun z => baseGaloisMap A K σ (baseLift A K x z)) he

end
end Q484.HeightFull.ProductBase


namespace Q484.HeightFull.ProductBase
open CategoryTheory AlgebraicGeometry TopologicalSpace
variable {F : Type} [Field F]
open Q484.Geometry

/-- Properness survives extension of the ground field. The second projection
is therefore quasi-compact and locally of finite type over a field. -/
theorem baseNoetherianScheme (A : AbelianVariety F) (K : Type) [Field K] [Algebra F K] :
    AlgebraicGeometry.IsNoetherian
      (Limits.pullback A.variety.hom (fieldSpecMap F K) : Scheme) := by
  have hp : IsProper (Limits.pullback.snd A.variety.hom (fieldSpecMap F K)) := by
    infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian
    (Limits.pullback.snd A.variety.hom (fieldSpecMap F K))
  have hcompact := QuasiCompact.compactSpace_of_compactSpace
    (Limits.pullback.snd A.variety.hom (fieldSpecMap F K))
  exact ⟨⟩

theorem baseNoetherian (A : AbelianVariety F) (K : Type) [Field K] [Algebra F K] :
    NoetherianSpace ↥(Limits.pullback A.variety.hom (fieldSpecMap F K) : Scheme) := by
  have := baseNoetherianScheme A K
  infer_instance

end Q484.HeightFull.ProductBase

namespace Q484.HeightFull.ProductBase
open CategoryTheory AlgebraicGeometry TopologicalSpace
variable {F : Type} [Field F]
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj

variable (A : AbelianVariety F) (K : Type) [Field K] [Algebra F K] [IsAlgClosed K]

set_option backward.isDefEq.respectTransparency false in
theorem baseSupport_of_closed
    (z : ↥(pullback A.variety.hom (fieldSpecMap F K) : Scheme))
    (hz : IsClosed {z}) : z ∈ Set.range (baseSupport A K) := by
  let B := Over.mk (pullback.snd A.variety.hom (fieldSpecMap F K))
  have : LocallyOfFiniteType B.hom := by
    change LocallyOfFiniteType (pullback.snd A.variety.hom (fieldSpecMap F K))
    infer_instance
  obtain ⟨q, hq⟩ := exists_point_of_closed B z hz
  have hw : q.left ≫ pullback.snd A.variety.hom (fieldSpecMap F K) = 𝟙 _ := Over.w q
  have hc : (q.left ≫ pullback.fst A.variety.hom (fieldSpecMap F K)) ≫
      A.variety.hom = fieldSpecMap F K := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hw, Category.id_comp]
  let x : A.pointsOver K := Additive.ofMul
    (Over.homMk (q.left ≫ pullback.fst A.variety.hom (fieldSpecMap F K)) hc)
  have he : baseLift A K x = q.left := by
    apply pullback.hom_ext
    · rw [baseLift_fst]
      rfl
    · rw [baseLift_snd]
      exact hw.symm
  refine ⟨x, ?_⟩
  unfold baseSupport
  rw [he]
  exact hq

set_option backward.isDefEq.respectTransparency false in
theorem baseSupport_dense : DenseRange (baseSupport A K) := by
  let B := Over.mk (pullback.snd A.variety.hom (fieldSpecMap F K))
  have : LocallyOfFiniteType B.hom := by
    change LocallyOfFiniteType (pullback.snd A.variety.hom (fieldSpecMap F K))
    infer_instance
  exact (dense_closedPoints_over_field B).mono (fun z hz => baseSupport_of_closed A K z hz)

end Q484.HeightFull.ProductBase

namespace Q484.HeightFull.ProductBase
open CategoryTheory AlgebraicGeometry TopologicalSpace Q484.Geometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
variable {F : Type} [Field F] (A : AbelianVariety F) (K : Type) [Field K] [Algebra F K]

theorem base_points_noetherian :
    letI := baseTopology A K
    NoetherianSpace (A.pointsOver K) := by
  letI := baseTopology A K
  letI := baseNoetherian A K
  exact Topology.IsInducing.noetherianSpace (i := baseSupport A K) ⟨rfl⟩

theorem dense_of_base [IsAlgClosed K] (x : A.points)
    (hd : letI := baseTopology A K
          Dense (AddSubgroup.zmultiples (A.extend K x) : Set (A.pointsOver K))) :
    DenseRange (fun n : ℤ => pointSupport A.variety (n • x).toMul) := by
  letI := baseTopology A K
  have : Surjective (fieldSpecMap F K) := by
    constructor
    intro z
    exact ⟨(⊥ : PrimeSpectrum K), Subsingleton.elim (α := PrimeSpectrum F) _ _⟩
  let π := pullback.fst A.variety.hom (fieldSpecMap F K)
  have hi : Topology.IsInducing (baseSupport A K) := ⟨rfl⟩
  intro z
  obtain ⟨w,rfl⟩ := π.surjective z
  apply closure_minimal _ isClosed_closure (image_closure_subset_closure_image π.continuous
    (Set.mem_image_of_mem π (baseSupport_dense A K w)))
  rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
  apply closure_mono _ (image_closure_subset_closure_image (π.continuous.comp hi.continuous)
    (Set.mem_image_of_mem _ (hd y)))
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
  refine ⟨n,?_⟩
  rw [← map_zsmul]
  change (n • x).toMul.left (⊥ : PrimeSpectrum F) =
    (baseLift A K (A.extend K (n • x)) ≫ pullback.fst _ _) (⊥ : PrimeSpectrum K)
  rw [baseLift_fst]
  exact congrArg (fun z : PrimeSpectrum F => (n • x).toMul.left z)
    (Subsingleton.elim (α := PrimeSpectrum F) _ _)

#print axioms dense_of_base
end Q484.HeightFull.ProductBase

