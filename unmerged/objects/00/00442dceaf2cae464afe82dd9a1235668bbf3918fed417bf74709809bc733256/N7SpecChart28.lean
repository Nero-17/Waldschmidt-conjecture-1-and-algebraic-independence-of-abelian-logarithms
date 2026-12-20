import Q484.HeightFull.N7SpecFactor27

namespace Q484.HeightFull
open AlgebraicGeometry CategoryTheory

set_option backward.isDefEq.respectTransparency false

theorem n7SpecChart28 {X : Scheme.{0}} {U V : X.Opens}
    (hU : IsAffineOpen U) [IsDomain Γ(X,U)] (i : V ⟶ U)
    (u : Γ(X,U)) (k : X.basicOpen u ⟶ V)
    {F : Type} [Field F] (j : Γ(X,V) →+* F) (hj : Function.Injective j)
    (s : F) (coord : j ((X.presheaf.map i.op).hom u) = s)
    (hs : s ≠ 0) (inv : ∃ y, j y = s⁻¹)
    (clear : ∀ x : Γ(X,V), ∃ n : ℕ, ∃ b : Γ(X,U),
      j x * s ^ n = j ((X.presheaf.map i.op).hom b)) :
    ∃ (_ : Algebra Γ(X,U) Γ(X,V)) (v : Γ(X,U)), IsLocalization.Away v Γ(X,V) ∧
      (∀ f, algebraMap Γ(X,U) Γ(X,V) f = (X.presheaf.map i.op).hom f) ∧
      j ((X.presheaf.map i.op).hom v) = s :=
  n7OriginChartOpen25 (X.presheaf.map i.op).hom j s hj u coord
    (n7SpecFactor27 hU i u k) hs inv clear

#print axioms n7SpecChart28
end Q484.HeightFull
