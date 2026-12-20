import Q484.HeightFull.PicGeoLocalPullback
import Q484.Main.EvalNonzero
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry Q484.Main
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1800000
private theorem picGeoAvoidPoint {B D : Scheme.{0}} (z : B ⟶ D)
    [IsClosedImmersion z] (p : D ⟶ B) (sec : z ≫ p = 𝟙 B)
    (d : D) (hd : d ∈ Set.range z) :
    D.fromSpecResidueField d ≫ p ≫ z = D.fromSpecResidueField d := by
  obtain ⟨b,rfl⟩ := hd
  apply (cancel_epi (Spec.map (z.residueFieldMap b))).mp
  rw [z.SpecMap_residueFieldMap_fromSpecResidueField_assoc,
    z.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Category.assoc z, sec, Category.id_comp]


private theorem picGeoAvoidEval {X : Scheme.{0}} (a : Γ(X, ⊤)) (x : X) :
    x ∉ X.basicOpen a ↔ (X.fromSpecResidueField x).appTop a = 0 := by
  let t := X.fromSpecResidueField x
  have he : sectionValue (L := ↑(X.residueField x)) ⊤ a t trivial =
      (Scheme.ΓSpecIso (X.residueField x)).hom (t.appTop a) := by
    unfold sectionValue
    erw [Scheme.Hom.appLE_eq_app t (U := ⊤)]
    rfl
  have hv := eval_nonzero (L := ↑(X.residueField x)) t a trivial
  erw [he] at hv
  have hpoint (q : Spec (X.residueField x)) : t q = x :=
    X.fromSpecResidueField_apply x q
  erw [hpoint] at hv
  have hzero : x ∉ X.basicOpen a ↔ t.appTop a = 0 := by
    rw [← hv,not_ne_iff]
    constructor
    · intro h
      have hh := ConcreteCategory.congr_hom (Scheme.ΓSpecIso (X.residueField x)).hom_inv_id
        (t.appTop a)
      simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply,h,map_zero] at hh
      exact hh.symm
    · intro h
      change t.appTop a = 0 at h
      rw [h,map_zero]

  exact hzero

private theorem picGeoAvoidNat {S T Y D E : Scheme.{0}} {p : Y ⟶ S} {i : T ⟶ S}
    (A : PicGeoLocal p i) (f : D ⟶ T) (k : E ⟶ D) (a : Γ(D, ⊤)) :
    ((A.coord (k ≫ f)).symm (k.appTop a)).val = k ≫ ((A.coord f).symm a).val := by
  change _ = (picGeoRestrictPre p i f k ((A.coord f).symm a)).val
  apply congrArg Subtype.val
  apply (A.coord (k ≫ f)).injective
  rw [Equiv.apply_symm_apply,A.natural,Equiv.apply_symm_apply]

private theorem picGeoAvoidOrigin {S T Y D : Scheme.{0}} {p : Y ⟶ S} {i : T ⟶ S}
    (A : PicGeoLocal p i) (zero : S ⟶ Y)
    (hz : i ≫ zero = ((A.coord (𝟙 T)).symm 0).val) (f : D ⟶ T) :
    ((A.coord f).symm 0).val = f ≫ i ≫ zero := by
  have e := picGeoAvoidNat A (𝟙 T) f 0
  rw [Category.comp_id,map_zero,← hz] at e
  exact e

private theorem picGeoAvoidZeros {S T Y X : Scheme.{0}} {p : Y ⟶ S} {i : T ⟶ S}
    (A : PicGeoLocal p i) (zero : S ⟶ Y) [IsClosedImmersion zero]
    (sec : zero ≫ p = 𝟙 S)
    (hz : i ≫ zero = ((A.coord (𝟙 T)).symm 0).val) (f : X ⟶ T) (a : Γ(X, ⊤)) (x : X) :
    ((A.coord f).symm a).val x ∈ Set.range zero ↔ x ∉ X.basicOpen a := by
  let t := X.fromSpecResidueField x
  let g := ((A.coord f).symm a).val
  rw [picGeoAvoidEval]
  constructor
  · intro hx
    apply (A.coord (t ≫ f)).symm.injective
    apply Subtype.ext
    rw [picGeoAvoidNat, picGeoAvoidOrigin A zero hz]
    have hg : g ≫ p = f ≫ i := ((A.coord f).symm a).property
    have he : t ≫ g = (t ≫ g) ≫ p ≫ zero := by
      unfold t
      rw [← g.SpecMap_residueFieldMap_fromSpecResidueField,Category.assoc,
        picGeoAvoidPoint zero p sec (g x) hx]
    rw [Category.assoc t g, ← Category.assoc g p, hg, Category.assoc] at he
    rw [Category.assoc t f]
    exact he
  intro ha
  have eq := picGeoAvoidNat A f t a
  change t.appTop a = 0 at ha
  rw [ha,picGeoAvoidOrigin A zero hz] at eq
  let s : Spec (X.residueField x) := (⊥ : PrimeSpectrum (X.residueField x))
  refine ⟨i ((t ≫ f) s),?_⟩
  have hp := congrArg (fun m : Spec (X.residueField x) ⟶ Y => m s) eq
  change zero (i ((t ≫ f) s)) = g (t s) at hp
  exact hp.trans (congrArg g (X.fromSpecResidueField_apply x s))

theorem picGeoChartAvoid {S : Scheme.{0}} (L : Over S) (zero : S ⟶ L.left)
    [IsClosedImmersion zero] (sec : zero ≫ L.hom = 𝟙 S)
    (U : S.Opens) (j : 𝔸(Unit; U.toScheme) ⟶ L.left)
    (H : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) j U.ι L.hom)
    (hz : U.ι ≫ zero = homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0) ≫ j)
    {X : Scheme.{0}} (f : X ⟶ U.toScheme) (a : Γ(X, ⊤)) :
    IsUnit a ↔ Set.range (homOfVector f (fun _ : Unit => a) ≫ j) ⊆ (Set.range zero)ᶜ := by
  have zeros := picGeoAvoidZeros (picGeoLocalPullback H) zero sec hz f a
  constructor
  · intro hu
    rintro _ ⟨x,rfl⟩ hx
    apply (zeros x).mp hx
    rw [Scheme.basicOpen_of_isUnit _ hu]
    trivial
  intro h
  apply X.toRingedSpace.isUnit_of_isUnit_germ ⊤ a
  intro x hx
  apply (X.mem_basicOpen a x hx).mp
  by_contra hn
  exact h ⟨x,rfl⟩ ((zeros x).mpr hn)

#print axioms picGeoChartAvoid
end Q484.HeightFull

