import Q484.Curve.MordellWeilRanks
import Q484.Geometry.Abelian

namespace Q484.Curve
open Module Q484.Geometry

theorem traceRankProperN7 (B : Type) [AddCommGroup B] [Module.Finite ℤ B]
    (hr : finrank ℤ B = 2) {K : Type} [Field K] [CharZero K]
    (L : B →+ (Fin 4 → K)) :
    Submodule.span K (Set.range L) ≠ ⊤ := by
  have hb := mordell_weil_span_bound (L := K) L
  intro h
  rw [h, finrank_top, finrank_pi, Fintype.card_fin, hr] at hb
  omega

#print axioms traceRankProperN7
end Q484.Curve

