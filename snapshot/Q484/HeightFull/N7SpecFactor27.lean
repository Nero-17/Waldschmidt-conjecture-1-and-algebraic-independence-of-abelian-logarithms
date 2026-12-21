import Q484.HeightFull.N7SpecImage26
import Mathlib.AlgebraicGeometry.AffineScheme

namespace Q484.HeightFull
open AlgebraicGeometry CategoryTheory

set_option backward.isDefEq.respectTransparency false

theorem n7SpecFactor27 {X : Scheme.{0}} {U V : X.Opens}
    (hU : IsAffineOpen U) (i : V ⟶ U) (u : Γ(X,U))
    (k : X.basicOpen u ⟶ V) :
    (PrimeSpectrum.basicOpen u : Set (PrimeSpectrum Γ(X,U))) ⊆
      Set.range (PrimeSpectrum.comap (X.presheaf.map i.op).hom) := by
  letI := hU.isLocalization_basicOpen u
  apply n7SpecImage26 u (X.presheaf.map i.op).hom (X.presheaf.map k.op).hom
  rw [← CommRingCat.hom_comp, ← X.presheaf.map_comp]
  rfl

theorem n7SpecFactorInjective27 {X : Scheme.{0}} {U V : X.Opens}
    (hU : IsAffineOpen U) [IsDomain Γ(X,U)] (i : V ⟶ U)
    (u : Γ(X,U)) (hu : u ≠ 0) (k : X.basicOpen u ⟶ V) :
    Function.Injective (X.presheaf.map i.op).hom :=
  n7RestrictInj24 _ (n7RestrictDense25 _ u hu (n7SpecFactor27 hU i u k))

#print axioms n7SpecFactorInjective27
end Q484.HeightFull
