import Q484.HeightFull.PicGeoChartAvoid
import Q484.HeightFull.PicIdealLift
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry CategoryTheory.Limits
open AlgebraicGeometry.AffineSpace
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K : Type} [Field K] (C : AbelianVariety K) (L : Over C.variety.left)
    (zero : C.variety.left ⟶ L.left) [IsClosedImmersion zero] (sec : zero ≫ L.hom = 𝟙 _)
    (U : C.variety.left.Opens) (j : 𝔸(Unit; U.toScheme) ⟶ L.left)
    (H : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) j U.ι L.hom)
    (hz : U.ι ≫ zero = homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0) ≫ j)
    {X Y : Scheme.{0}} (f : X ⟶ U.toScheme)

def picGeoChartUnit (sec : zero ≫ L.hom = 𝟙 _)
    (U : C.variety.left.Opens) (j : 𝔸(Unit; U.toScheme) ⟶ L.left)
    (H : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) j U.ι L.hom)
    (hz : U.ι ≫ zero = homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0) ≫ j)
    {X : Scheme.{0}} (f : X ⟶ U.toScheme) :
    Γ(X, ⊤)ˣ ≃ PicGeoPt (picIdealProj C L zero).left (f ≫ U.ι) := by
  let A := (picGeoLocalPullback H).coord f
  have avoid (a : Γ(X, ⊤)) : IsUnit a ↔ Set.range (A.symm a).val ⊆ (Set.range zero)ᶜ :=
    picGeoChartAvoid L zero sec U j H hz f a
  let F : Γ(X, ⊤)ˣ → PicGeoPt (picIdealProj C L zero).left (f ≫ U.ι) := fun a =>
    ⟨picIdealLift C L zero (A.symm a.val).val ((avoid a.val).mp a.isUnit),by
      have h : (picIdealInc C L zero).left ≫ L.hom = (picIdealProj C L zero).left :=
        Over.w (picIdealInc C L zero)
      rw [← h,← Category.assoc,picIdealLift_fac]
      exact (A.symm a.val).property⟩
  have fac (a : Γ(X, ⊤)ˣ) :
      (F a).val ≫ (picIdealInc C L zero).left = (A.symm a.val).val :=
    picIdealLift_fac C L zero (A.symm a.val).val ((avoid a.val).mp a.isUnit)
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro a b h
    apply Units.ext
    apply A.symm.injective
    apply Subtype.ext
    rw [← fac,← fac,h]
  intro y
  let z : PicGeoPt L.hom (f ≫ U.ι) :=
    ⟨y.val ≫ (picIdealInc C L zero).left,by
      rw [Category.assoc,Over.w (picIdealInc C L zero)]
      exact y.property⟩
  have hu : IsUnit (A z) := by
    apply (avoid _).mpr
    rw [Equiv.symm_apply_apply,← picIdealComplement C L zero]
    rintro _ ⟨x,rfl⟩
    exact ⟨y.val x,rfl⟩
  refine ⟨hu.unit,Subtype.ext ?_⟩
  apply (cancel_mono (picIdealInc C L zero).left).mp
  exact (fac hu.unit).trans (congrArg Subtype.val (A.symm_apply_apply z))

theorem picGeoChartUnit_fac (a : Γ(X, ⊤)ˣ) :
    (picGeoChartUnit C L zero sec U j H hz f a).val ≫ (picIdealInc C L zero).left =
      homOfVector f (fun _ : Unit => a.val) ≫ j := by
  exact picIdealLift_fac C L zero _ ((picGeoChartAvoid L zero sec U j H hz f a.val).mp a.isUnit)

theorem picGeoChartUnit_symm (y : PicGeoPt (picIdealProj C L zero).left (f ≫ U.ι)) :
    homOfVector f (fun _ : Unit => ((picGeoChartUnit C L zero sec U j H hz f).symm y).val) ≫ j =
      y.val ≫ (picIdealInc C L zero).left := by
  rw [← picGeoChartUnit_fac C L zero sec U j H hz f,Equiv.apply_symm_apply]

theorem picGeoChartUnit_pre (k : Y ⟶ X) (a : Γ(X, ⊤)ˣ) :
    (picGeoChartUnit C L zero sec U j H hz (k ≫ f) (picGeoGlueUnit k a)).val =
      k ≫ (picGeoChartUnit C L zero sec U j H hz f a).val := by
  apply (cancel_mono (picIdealInc C L zero).left).mp
  rw [picGeoChartUnit_fac,Category.assoc k _ (picIdealInc C L zero).left,picGeoChartUnit_fac,← Category.assoc k]
  refine congrArg (fun g => g ≫ j) ?_
  apply AffineSpace.hom_ext
  · rw [homOfVector_over,Category.assoc,homOfVector_over]
  intro i
  simp only [Scheme.Hom.comp_appTop,ConcreteCategory.comp_apply,
    homOfVector_appTop_coord]
  rfl

def picGeoChartUnitOver (sec : zero ≫ L.hom = 𝟙 _)
    (U : C.variety.left.Opens) (j : 𝔸(Unit; U.toScheme) ⟶ L.left)
    (H : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) j U.ι L.hom)
    (hz : U.ι ≫ zero = homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0) ≫ j)
    {T : Over (Spec (.of K))} (g : T.left ⟶ U.toScheme)
    (hg : (g ≫ U.ι) ≫ C.variety.hom = T.hom) :
    Γ(T.left, ⊤)ˣ ≃ {y : T ⟶ picIdealTotal C L zero // y.left ≫ (picIdealProj C L zero).left = g ≫ U.ι} :=
  (picGeoChartUnit C L zero sec U j H hz g).trans
    { toFun := fun y => ⟨Over.homMk y.val (by
        rw [← Over.w (picIdealProj C L zero),← Category.assoc,y.property,hg]),y.property⟩
      invFun := fun y => ⟨y.val.left,y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (Over.OverMorphism.ext rfl) }

#print axioms picGeoChartUnit
#print axioms picGeoChartUnit_fac
#print axioms picGeoChartUnit_symm
#print axioms picGeoChartUnit_pre
#print axioms picGeoChartUnitOver
end
end Q484.HeightFull


