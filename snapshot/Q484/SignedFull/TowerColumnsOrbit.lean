import Q484.SignedFull.PoincareFullScale

namespace Q484.Height
open Q484.Main Q484.Criterion Q484.Crystal Q484.Readout Q484.Stopping Q484.Upper
open scoped Classical
variable {I J : Type} [Finite I] [Finite J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

/-- Transport the final orbit after the sampling witnesses have been fixed. -/
theorem towerColumnsOrbit {row col : J → I} {e n : ℤ}
    {r : ℕ} {w : Col I J → ℂ} {H : ℕ → ℕ → ℤ} {j levels : ℕ → ℕ}
    (orbit : StoppedOrbit row col e n r w H j levels)
    (orientation : e = 1) (normalization : n = 1) :
    StoppedOrbit row col 1 1 r w H j levels := by
  subst e
  subst n
  exact orbit

#print axioms towerColumnsOrbit
end Q484.Height
