import Q484.HeightFull.PicIdealLift
import Q484.SingleCrystal.WindowTorusPoints

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height.IntegralTorus
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1500000
noncomputable section
variable {K : Type} [Field K] (C : AbelianVariety K) (L : Over C.variety.left)
    (zero : C.variety.left ⟶ L.left) [IsClosedImmersion zero]
    (X : Over (Spec (.of K)))

def picIdealAxisLine
    (linear : Γ(X.left, ⊤) ≃
      {f : X.left ⟶ L.left // f ≫ L.hom = (1 : X ⟶ C.variety).left})
    (avoid : ∀ a, IsUnit a ↔ Set.range (linear a).val ⊆ (Set.range zero)ᶜ) :
    (X ⟶ schemeTorus K Unit) ≃
      {y : X ⟶ picIdealTotal C L zero // y ≫ picIdealProj C L zero = 1} := by
  let units : (Unit → Γ(X.left, ⊤)ˣ) ≃ Γ(X.left, ⊤)ˣ :=
    ⟨fun f => f (), fun a _ => a, by intro f; funext i; cases i; rfl, fun _ => rfl⟩
  refine ((Q484.JointCrystal.WindowTorus.pointEquiv K Unit X).trans units).trans ?_
  let lift := fun u : Γ(X.left, ⊤)ˣ =>
    picIdealLift C L zero (linear u.val).val ((avoid u.val).mp u.isUnit)
  have fac (u : Γ(X.left, ⊤)ˣ) :
      lift u ≫ (picIdealInc C L zero).left = (linear u.val).val :=
    picIdealLift_fac C L zero _ _
  have base (u : Γ(X.left, ⊤)ˣ) :
      lift u ≫ (picIdealProj C L zero).left = (1 : X ⟶ C.variety).left := by
    have hw : (picIdealInc C L zero).left ≫ L.hom = (picIdealProj C L zero).left := Over.w (picIdealInc C L zero)
    rw [← hw, ← Category.assoc,fac]
    exact (linear u.val).property
  let F : Γ(X.left, ⊤)ˣ → {y : X ⟶ picIdealTotal C L zero //
      y ≫ picIdealProj C L zero = 1} := fun u =>
    ⟨Over.homMk (lift u) (by
      rw [← Over.w (picIdealProj C L zero), ← Category.assoc,base]
      exact Over.w (1 : X ⟶ C.variety)), Over.OverMorphism.ext (base u)⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro u v eq
    have h : lift u = lift v := congrArg (fun y => y.val.left) eq
    apply Units.ext
    apply linear.injective
    apply Subtype.ext
    rw [← fac, ← fac, h]
  intro y
  let f := y.val.left ≫ (picIdealInc C L zero).left
  have hf : f ≫ L.hom = (1 : X ⟶ C.variety).left := by
    unfold f
    rw [Category.assoc, Over.w (picIdealInc C L zero)]
    exact congrArg (fun g : X ⟶ C.variety => g.left) y.property
  let a := linear.symm ⟨f,hf⟩
  have ha : (linear a).val = f := congrArg Subtype.val (linear.apply_symm_apply ⟨f,hf⟩)
  have hu : IsUnit a := by
    apply (avoid a).mpr
    rw [ha, ← picIdealComplement C L zero]
    rintro _ ⟨x,rfl⟩
    exact ⟨y.val.left x,rfl⟩
  refine ⟨hu.unit, Subtype.ext (Over.OverMorphism.ext ?_)⟩
  change lift hu.unit = y.val.left
  apply (cancel_mono (picIdealInc C L zero).left).mp
  exact (fac hu.unit).trans ha

theorem picIdealAxisAvoid
    (linear : Γ(X.left, ⊤) ≃
      {f : X.left ⟶ L.left // f ≫ L.hom = (1 : X ⟶ C.variety).left})
    (zeros : ∀ a x, (linear a).val x ∈ Set.range zero ↔ x ∉ X.left.basicOpen a)
    (a : Γ(X.left, ⊤)) :
    IsUnit a ↔ Set.range (linear a).val ⊆ (Set.range zero)ᶜ := by
  constructor
  · intro hu
    rintro _ ⟨x,rfl⟩ hz
    apply (zeros a x).mp hz
    rw [Scheme.basicOpen_of_isUnit _ hu]
    trivial
  intro h
  apply X.left.toRingedSpace.isUnit_of_isUnit_germ ⊤ a
  intro x hx
  apply (X.left.mem_basicOpen a x hx).mp
  by_contra hn
  exact h ⟨x,rfl⟩ ((zeros a x).mpr hn)

theorem picIdealAxisLine_fac
    (linear : Γ(X.left, ⊤) ≃
      {f : X.left ⟶ L.left // f ≫ L.hom = (1 : X ⟶ C.variety).left})
    (avoid : ∀ a, IsUnit a ↔ Set.range (linear a).val ⊆ (Set.range zero)ᶜ)
    (z : X ⟶ schemeTorus K Unit) :
    (picIdealAxisLine C L zero X linear avoid z).val.left ≫ (picIdealInc C L zero).left =
      (linear (Q484.JointCrystal.WindowTorus.pointEquiv K Unit X z ()).val).val := by
  let u := Q484.JointCrystal.WindowTorus.pointEquiv K Unit X z ()
  exact picIdealLift_fac C L zero (linear u.val).val ((avoid u.val).mp u.isUnit)

theorem picIdealAxisLine_natural
    (linear : ∀ U : Over (Spec (.of K)), Γ(U.left, ⊤) ≃
      {f : U.left ⟶ L.left // f ≫ L.hom = (1 : U ⟶ C.variety).left})
    (avoid : ∀ U a, IsUnit a ↔ Set.range (linear U a).val ⊆ (Set.range zero)ᶜ)
    (nat : ∀ (U V : Over (Spec (.of K))) (g : V ⟶ U) (a : Γ(U.left, ⊤)),
      (linear V (g.left.appTop a)).val = g.left ≫ (linear U a).val)
    (U V : Over (Spec (.of K))) (g : V ⟶ U) (z : U ⟶ schemeTorus K Unit) :
    (picIdealAxisLine C L zero V (linear V) (avoid V) (g ≫ z)).val =
      g ≫ (picIdealAxisLine C L zero U (linear U) (avoid U) z).val := by
  apply Over.OverMorphism.ext
  apply (cancel_mono (picIdealInc C L zero).left).mp
  change _ = (g.left ≫ (picIdealAxisLine C L zero U (linear U) (avoid U) z).val.left) ≫ _
  rw [Category.assoc, picIdealAxisLine_fac, picIdealAxisLine_fac]
  refine Eq.trans (congrArg (fun u : Γ(V.left, ⊤)ˣ => (linear V u.val).val)
    (Q484.JointCrystal.WindowTorus.natural K Unit U g z ())) ?_
  exact nat U V g (Q484.JointCrystal.WindowTorus.pointEquiv K Unit U z ()).val

#print axioms picIdealAxisLine_natural
#print axioms picIdealAxisAvoid
#print axioms picIdealAxisLine_fac
#print axioms picIdealAxisLine
end
end Q484.HeightFull



