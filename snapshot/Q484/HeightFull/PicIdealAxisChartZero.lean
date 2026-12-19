import Q484.HeightFull.PicIdealAxisLine
import Q484.Main.EvalNonzero

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem picIdealAxisPoint {B D : Scheme.{0}} (z : B ⟶ D)
    [IsClosedImmersion z] (p : D ⟶ B) (sec : z ≫ p = 𝟙 B)
    (d : D) (hd : d ∈ Set.range z) :
    D.fromSpecResidueField d ≫ p ≫ z = D.fromSpecResidueField d := by
  obtain ⟨b,rfl⟩ := hd
  apply (cancel_epi (Spec.map (z.residueFieldMap b))).mp
  rw [z.SpecMap_residueFieldMap_fromSpecResidueField_assoc,
    z.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Category.assoc z, sec, Category.id_comp]

theorem picIdealAxisChartZero {K : Type} [Field K] (C : AbelianVariety K)
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    [IsClosedImmersion zero] (sec : zero ≫ L.hom = 𝟙 _)
    (linear : ∀ U : Over (Spec (.of K)), Γ(U.left, ⊤) ≃
      {f : U.left ⟶ L.left // f ≫ L.hom = (1 : U ⟶ C.variety).left})
    (nat : ∀ (U V : Over (Spec (.of K))) (g : V ⟶ U) (a : Γ(U.left, ⊤)),
      (linear V (g.left.appTop a)).val = g.left ≫ (linear U a).val)
    (origin : ∀ U, (linear U 0).val = (1 : U ⟶ C.variety).left ≫ zero)
    (X : Over (Spec (.of K))) (a : Γ(X.left, ⊤)) (x : X.left) :
    (linear X a).val x ∈ Set.range zero ↔ x ∉ X.left.basicOpen a := by
  let t := X.left.fromSpecResidueField x
  let U := Over.mk (t ≫ X.hom)
  let g : U ⟶ X := Over.homMk t rfl
  let f := (linear X a).val
  have he : sectionValue ⊤ a t trivial =
      (Scheme.ΓSpecIso (X.left.residueField x)).hom (t.appTop a) := by
    unfold sectionValue
    erw [Scheme.Hom.appLE_eq_app t (U := ⊤)]
    rfl
  have hv := eval_nonzero (L := ↑(X.left.residueField x)) t a trivial
  rw [he] at hv
  have hpoint (q : Spec (X.left.residueField x)) : t q = x :=
    X.left.fromSpecResidueField_apply x q
  erw [hpoint] at hv
  have hzero : x ∉ X.left.basicOpen a ↔ g.left.appTop a = 0 := by
    rw [← hv,not_ne_iff]
    constructor
    · intro h
      have hh := ConcreteCategory.congr_hom (Scheme.ΓSpecIso (X.left.residueField x)).hom_inv_id
        (t.appTop a)
      simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply,h,map_zero] at hh
      exact hh.symm
    · intro h
      change t.appTop a = 0 at h
      rw [h,map_zero]
  rw [hzero]
  constructor
  · intro hx
    apply (linear U).injective
    apply Subtype.ext
    rw [nat,origin]
    have hp : g.left ≫ f ≫ L.hom = (1 : U ⟶ C.variety).left := by
      rw [show f ≫ L.hom = _ from (linear X a).property]
      exact congrArg (fun k : U ⟶ C.variety => k.left) (MonObj.comp_one g)
    rw [← hp,Category.assoc,Category.assoc f L.hom zero,← Category.assoc g.left f]
    change t ≫ f = (t ≫ f) ≫ L.hom ≫ zero
    unfold t
    rw [← f.SpecMap_residueFieldMap_fromSpecResidueField,Category.assoc,
      picIdealAxisPoint zero L.hom sec (f x) hx]
  intro ha
  have eq := nat X U g a
  rw [ha,origin] at eq
  let s : U.left := (⊥ : PrimeSpectrum (X.left.residueField x))
  refine ⟨(1 : U ⟶ C.variety).left s,?_⟩
  have hp := congrArg (fun m : U.left ⟶ L.left => m s) eq
  change zero ((1 : U ⟶ C.variety).left s) = f (t s) at hp
  exact hp.trans (congrArg f (X.left.fromSpecResidueField_apply x s))

#print axioms picIdealAxisChartZero
end Q484.HeightFull
