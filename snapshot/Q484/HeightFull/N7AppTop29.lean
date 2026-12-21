import Q484.HeightFull.N7SpecFactor27

namespace Q484.HeightFull
open AlgebraicGeometry CategoryTheory

set_option backward.isDefEq.respectTransparency false

theorem n7AppTop29 {X : Scheme.{0}} {U V : X.Opens} (h : V ≤ U) :
    (X.homOfLE h).appTop ≫ V.topIso.hom =
      U.topIso.hom ≫ X.presheaf.map (homOfLE h).op := by
  exact X.restrictFunctorΓ.hom.naturality (homOfLE h).op

theorem n7AppTopInj29 {X : Scheme.{0}} {U V : X.Opens}
    (hU : IsAffineOpen U) [IsDomain Γ(X,U)] (h : V ≤ U)
    (u : Γ(X,U)) (hu : u ≠ 0) (k : X.basicOpen u ⟶ V) :
    Function.Injective (X.homOfLE h).appTop.hom := by
  intro a b e
  have step (x : Γ(U.toScheme,⊤)) :
      V.topIso.hom.hom ((X.homOfLE h).appTop.hom x) =
      (X.presheaf.map (homOfLE h).op).hom (U.topIso.hom.hom x) :=
    congrArg (fun f : Γ(U.toScheme,⊤) ⟶ Γ(X,V) => f.hom x) (n7AppTop29 h)
  apply U.topIso.commRingCatIsoToRingEquiv.injective
  apply n7SpecFactorInjective27 hU (homOfLE h) u hu k
  exact (step a).symm.trans ((congrArg V.topIso.hom.hom e).trans (step b))

#print axioms n7AppTopInj29
end Q484.HeightFull
