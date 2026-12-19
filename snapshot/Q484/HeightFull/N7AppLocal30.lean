import Q484.HeightFull.N7AppTop29

namespace Q484.HeightFull
open AlgebraicGeometry CategoryTheory

set_option backward.isDefEq.respectTransparency false

theorem n7AppLocal30 {X : Scheme.{0}} {U V : X.Opens}
    (hU : IsAffineOpen U) [IsDomain Γ(X,U)] (h : V ≤ U)
    (u : Γ(U.toScheme,⊤)) (k : X.basicOpen (U.topIso.hom.hom u) ⟶ V)
    {F : Type} [Field F] (j : Γ(V.toScheme,⊤) →+* F)
    (hj : Function.Injective j) (s : F)
    (coord : j ((X.homOfLE h).appTop.hom u) = s) (hs : s ≠ 0)
    (inv : ∃ y, j y = s⁻¹)
    (clear : ∀ x : Γ(V.toScheme,⊤), ∃ n : ℕ, ∃ b : Γ(U.toScheme,⊤),
      j x * s ^ n = j ((X.homOfLE h).appTop.hom b)) :
    ∃ (_ : Algebra Γ(U.toScheme,⊤) Γ(V.toScheme,⊤)) (v : Γ(U.toScheme,⊤)),
      IsLocalization.Away v Γ(V.toScheme,⊤) ∧
      (∀ f, algebraMap Γ(U.toScheme,⊤) Γ(V.toScheme,⊤) f =
        (X.homOfLE h).appTop.hom f) ∧ j ((X.homOfLE h).appTop.hom v) = s := by
  have hu : U.topIso.hom.hom u ≠ 0 := by
    intro hz
    have eq : u = 0 := U.topIso.commRingCatIsoToRingEquiv.injective
      (hz.trans (map_zero U.topIso.hom.hom).symm)
    exact hs (by rw [← coord,eq,map_zero,map_zero])
  exact n7OriginChart23 (X.homOfLE h).appTop.hom j s hj
    (n7AppTopInj29 hU h _ hu k) ⟨u,coord⟩ hs inv clear

#print axioms n7AppLocal30
end Q484.HeightFull
