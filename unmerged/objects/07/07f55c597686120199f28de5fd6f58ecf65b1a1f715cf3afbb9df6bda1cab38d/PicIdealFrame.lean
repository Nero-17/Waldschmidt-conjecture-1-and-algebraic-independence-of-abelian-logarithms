import Q484.HeightFull.ActionPolarParam
import Q484.HeightFull.PicSourceFrame
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {C : AbelianVariety K} [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
attribute [local instance] sectionAlgebra

theorem picIdealUnit {R : Type*} [CommRing R] [IsDomain R] {x f : R}
    (hx : x ≠ 0) (h : Ideal.span ({x} : Set R) = Ideal.span ({f} : Set R)) :
    ∃ u : R, IsUnit u ∧ f = x * u := by
  have hf : f ∈ Ideal.span ({x} : Set R) := h.symm ▸ Ideal.subset_span (Set.mem_singleton f)
  have hg : x ∈ Ideal.span ({f} : Set R) := h ▸ Ideal.subset_span (Set.mem_singleton x)
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hf
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hg
  have h1 : u * v = 1 := by
    apply mul_left_cancel₀ hx
    rw [← mul_assoc, ← hu, ← hv, mul_one]
  exact ⟨u, ⟨⟨u,v,h1,(mul_comm v u).trans h1⟩,rfl⟩,hu⟩

theorem picIdealRestrict {R S : Type*} [CommRing R] [CommRing S]
    {F : Type*} [FunLike F R S] [RingHomClass F R S] (g : F)
    {x z f : R} (h : Ideal.span ({x,z} : Set R) = Ideal.span ({f} : Set R)) :
    Ideal.span ({g x,g z} : Set S) = Ideal.span ({g f} : Set S) := by
  have he := congrArg (Ideal.map (g : R →+* S)) h
  simpa only [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, RingHom.coe_coe] using he

theorem picIdealComp {W V Z : C.variety.left.Opens} (h : W ≤ V) (k : V ≤ Z)
    (f : Γ((vectorOpen C Z).left, ⊤)) :
    (vectorOpenLE C h).left.appTop ((vectorOpenLE C k).left.appTop f) =
      (vectorOpenLE C (h.trans k)).left.appTop f := by
  have he : (vectorOpenLE C h).left ≫ (vectorOpenLE C k).left =
      (vectorOpenLE C (h.trans k)).left := by
    apply (cancel_mono Z.ι).mp
    rw [Category.assoc]
    change Scheme.homOfLE _ h ≫ Scheme.homOfLE _ k ≫ Z.ι = Scheme.homOfLE _ (h.trans k) ≫ Z.ι
    rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  change ((vectorOpenLE C h).left ≫ (vectorOpenLE C k).left).appTop f = _
  rw [he]

variable (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)

theorem picIdealOverlap (a : K)
    (cubic : vectorOpenPivotRatio e 2 = (vectorOpenPivotRatio e 0)^3 +
      algebraMap K _ a * vectorOpenPivotRatio e 0 * (vectorOpenPivotRatio e 2)^2 +
      algebraMap K _ b * (vectorOpenPivotRatio e 2)^3)
    {W V : C.variety.left.Opens} (hw : W ≤ e ⁻¹ᵁ U K 1) (hv : V ≤ W)
    (hp : V ≤ actionPolarOpen e b)
    (f : Γ((vectorOpen C W).left, ⊤))
    (hf : Ideal.span ({(vectorOpenLE C hw).left.appTop (vectorOpenPivotRatio e 0),
      (vectorOpenLE C hw).left.appTop (vectorOpenPivotRatio e 2)} :
      Set Γ((vectorOpen C W).left, ⊤)) = Ideal.span ({f} : Set Γ((vectorOpen C W).left, ⊤))) :
    Ideal.span ({(vectorOpenLE C hp).left.appTop (actionPolarParam e b)} :
      Set Γ((vectorOpen C V).left, ⊤)) = Ideal.span ({(vectorOpenLE C hv).left.appTop f} :
      Set Γ((vectorOpen C V).left, ⊤)) := by
  have h := picIdealRestrict (vectorOpenLE C hv).left.appTop.hom hf
  have k := picIdealRestrict (vectorOpenLE C hp).left.appTop.hom (actionPolarIdeal e b a cubic)
  rw [picIdealComp, picIdealComp] at h k
  exact k.symm.trans h
#print axioms picIdealOverlap
