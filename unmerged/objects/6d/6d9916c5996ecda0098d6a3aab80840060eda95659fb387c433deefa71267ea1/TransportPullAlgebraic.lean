import Q484.Crystal.TraceFinitePull

namespace Q484.CrystalFull
open Polynomial Q484.Crystal
variable {k : Type*} [Field k]

theorem transportPullAlgebraic (V W : WeierstrassCurve.Affine k)
    [V.IsElliptic] [W.IsElliptic] (u : W.FunctionField →ₐ[k] V.FunctionField)
    (z : V.FunctionField) : IsAlgebraic u.range z := by
  letI := u.toRingHom.toAlgebra
  letI : Module.Finite W.FunctionField V.FunctionField := trace_finite_pull V W u
  obtain ⟨p,hp,he⟩ := Algebra.IsAlgebraic.isAlgebraic (R := W.FunctionField) z
  refine ⟨p.map u.rangeRestrict.toRingHom, ?_, ?_⟩
  · apply Polynomial.map_ne_zero_of_injective _ hp
    intro a b h
    exact u.injective (congrArg Subtype.val h)
  · rw [aeval_def, eval₂_map]
    exact he

#print axioms transportPullAlgebraic
end Q484.CrystalFull
