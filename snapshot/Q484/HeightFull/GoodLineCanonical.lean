import Q484.HeightFull.GoodLineZero
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable def goodLineFanIso {C : Type*} [Category C] {J : Type} {L : J → C}
    [HasProduct L] {P : C} (e : P ≅ ∏ᶜ L) :
    IsLimit (Fan.mk (f := L) P (fun j => e.hom ≫ Pi.π L j)) := by
  refine IsLimit.ofIsoLimit (limit.isLimit (Discrete.functor L)) ?_
  exact (Fan.ext e (fun _ => rfl)).symm

variable {T : Scheme.{0}} {I J : Type} [Finite I] [Finite J]

theorem goodLineCanonical {X Y Z : Over T} [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]
    (π : X ⟶ Z) (pr : I → (Z ⟶ Y)) (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))
    (E : J → Over Z.left) (zero : ∀ j, Z.left ⟶ (E j).left)
    (charts : ∀ j, ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧ GoodLineChart (E j) (zero j) U)
    (e : Over.mk π.left ≅ ∏ᶜ fun j => goodLinePunctured (charts j)) :
    IsSeparated X.hom ∧ LocallyOfFiniteType X.hom ∧
    (∀ j, ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧ LineChart (E j) (zero j) U) ∧
    (∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ X.left, s ≫ π.left = U.ι) :=
  goodLineModel π pr fan E (fun j => goodLinePunctured (charts j)) zero
    (fun j => goodLine_zero_section (charts j)) (fun j => goodLineInclusion (charts j))
    (fun j => goodLineInclusion_range (charts j))
    (fun j => e.hom ≫ Pi.π (fun k => goodLinePunctured (charts k)) j)
    (goodLineFanIso e) charts

theorem goodLineBase {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    (s : A) [IsLocalization.Away s R] :
    Mono (Spec.map (CommRingCat.ofHom (algebraMap A R))) ∧
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap A R))) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A R))) :=
    IsOpenImmersion.of_isLocalization s
  exact ⟨inferInstance, inferInstance⟩

open NumberField
variable {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra (𝓞 K) R]

noncomputable def goodLineAlgebra (R : Type) [CommRing R] [Algebra (𝓞 K) R]
    (s : 𝓞 K) [IsLocalization.Away s R] (hs : s ≠ 0) : Algebra R K :=
  (IsLocalization.Away.lift s (S := R) (g := algebraMap (𝓞 K) K)
    (isUnit_iff_ne_zero.mpr ((IsFractionRing.injective (𝓞 K) K).ne hs |>.trans_eq (map_zero _)))).toAlgebra

theorem goodLineAlgebra_eq (s : 𝓞 K) [IsLocalization.Away s R] (hs : s ≠ 0) (x : 𝓞 K) :
    letI := goodLineAlgebra R s hs
    algebraMap R K (algebraMap (𝓞 K) R x) = (x : K) := by
  exact IsLocalization.Away.lift_eq s (S := R) (g := algebraMap (𝓞 K) K)
    (isUnit_iff_ne_zero.mpr ((IsFractionRing.injective (𝓞 K) K).ne hs |>.trans_eq (map_zero _))) x

end Q484.Height
