import Q484.Curve.FieldDoubleReduced
import Q484.Rank.BaseDescent
import Q484.Geometry.ExtensionClasses
import Q484.Geometry.MonHom

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] {A : AbelianVariety K}
  (E F : VectorExtension A) (L : Type) [Field L] [Algebra K L]

structure ActualArrowOver where
  app : ∀ {T : Over (Spec (.of K))}, (T ⟶ Over.mk (fieldSpecMap K L)) →
    (T ⟶ E.total) → (T ⟶ F.total)
  natural : ∀ {T U : Over (Spec (.of K))} (a : U ⟶ T) (s : T ⟶ Over.mk (fieldSpecMap K L))
    (x : T ⟶ E.total), a ≫ app s x = app (a ≫ s) (a ≫ x)
  mul : ∀ {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L))
    (x y : T ⟶ E.total), app s (x * y) = app s x * app s y
  proj : ∀ {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L))
    (x : T ⟶ E.total), app s x ≫ F.projection = x ≫ E.projection

def actualArrowExtend (f : E.arrows F) : ActualArrowOver E F L where
  app _ x := x ≫ f.val
  natural _ _ _ := (Category.assoc _ _ _).symm
  mul _ x y := by
    haveI : IsMonHom f.val := f.property.1
    exact MonObj.mul_comp x y f.val
  proj _ x := by rw [Category.assoc, f.property.2]

def actualArrowTwist (u : ActualArrowOver E F L) (σ : L ≃ₐ[K] L) :
    ActualArrowOver E F L where
  app s x := u.app (s ≫ galoisArrow σ) x
  natural a s x := by rw [u.natural, Category.assoc a s]
  mul _ _ _ := u.mul _ _ _
  proj _ _ := u.proj _ _

theorem actualArrowCover (T : Over (Spec (.of K))) :
    EffectiveEpi (pullback.fst T.hom (fieldSpecMap K L)) := by
  have h : Flat (fieldSpecMap K L) ∧ Surjective (fieldSpecMap K L) := by
    apply (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap K L))).mpr
    change (algebraMap K L).FaithfullyFlat
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  obtain ⟨_,_⟩ := h
  infer_instance

def actualArrowTest (T : Over (Spec (.of K))) :=
  Over.mk (pullback.fst T.hom (fieldSpecMap K L) ≫ T.hom)

def actualArrowFirst (T : Over (Spec (.of K))) : actualArrowTest L T ⟶ T :=
  Over.homMk (pullback.fst _ _) rfl

def actualArrowSecond (T : Over (Spec (.of K))) :
    actualArrowTest L T ⟶ Over.mk (fieldSpecMap K L) :=
  Over.homMk (pullback.snd T.hom (fieldSpecMap K L)) pullback.condition.symm

theorem actualArrowCancel {T Y : Over (Spec (.of K))} {f g : T ⟶ Y}
    (h : actualArrowFirst L T ≫ f = actualArrowFirst L T ≫ g) : f = g := by
  haveI := actualArrowCover L T
  apply Over.OverMorphism.ext
  apply (cancel_epi (pullback.fst T.hom (fieldSpecMap K L))).mp
  exact congrArg (fun z : actualArrowTest L T ⟶ Y => z.left) h

theorem actualArrowDoubleReduced [CharZero K] [Algebra.IsAlgebraic K L] :
    AlgebraicGeometry.IsReduced (pullback (pullback.fst E.total.hom (fieldSpecMap K L))
      (pullback.fst E.total.hom (fieldSpecMap K L))) := by
  haveI : Smooth E.total.hom := by rw [← Over.w E.projection]; infer_instance
  letI : AlgebraicGeometry.IsReduced (pullback E.total.hom (fieldSpecMap K L)) :=
    reduced_smooth_scheme (pullback.snd E.total.hom (fieldSpecMap K L))
  letI := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd E.total.hom (fieldSpecMap K L))
  letI := field_geometrically_reduced (F := K) L
  letI : Flat (fieldSpecMap K L) :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap K L))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance) |>.1
  letI : AlgebraicGeometry.IsReduced (pullback
      (pullback.fst E.total.hom (fieldSpecMap K L) ≫ E.total.hom) (fieldSpecMap K L)) :=
    by infer_instance
  exact isReduced_of_isOpenImmersion (pullbackRightPullbackFstIso E.total.hom
    (fieldSpecMap K L) (pullback.fst E.total.hom (fieldSpecMap K L))).hom

#print axioms actualArrowDoubleReduced
end
end Q484.HeightFull
