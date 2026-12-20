import Q484.Katz.Entry76Realize
import Q484.Katz.Entry76Extend
import Q484.Katz.Entry76Density

namespace Q484.Katz

variable {K : Type} [NormedField K] [DecidableEq K] (W : WeierstrassCurve K)
    {R : Type*} [Ring R] (act : R →+* AddMonoid.End W.toAffine.Point)

/-- Geometric inputs on self-morphisms of the complete curve. -/
def entry76Geometry : Prop :=
  ∃ (M : Type 1) (eval : M → W.toAffine.Point → W.toAffine.Point),
    principalExtension W M eval ∧ Entry76Density W eval ∧
    ∀ m, eval m 0 = 0 → ∃ a : R, ∀ x, act a x = eval m x

theorem entry76_geometry [CharZero K] [IsAlgClosed K] [W.IsElliptic]
    (h : entry76Geometry W act) :
    ∀ (f : AddMonoid.End W.toAffine.Point) (D : Set W.toAffine.Point),
      Dᶜ.Finite → regularOn W f D → ∃ a : R, ∀ x ∈ D, act a x = f x := by
  obtain ⟨M,eval,ext,density,origin⟩ := h
  exact entry76_realize W act M eval (entry76_extend W M eval ext) density.rigid origin

#print axioms entry76_geometry
end Q484.Katz
