import Q484.HeightFull.LongTorsionPoint
namespace Q484.CrystalFull
open Q484.Crystal Q484.Height
theorem manyTorsionIntegral {O L : Type} [CommRing O] [NormedField L] [DecidableEq L]
    [IsUltrametricDist L] [CharZero L] [Algebra O L] (W : WeierstrassCurve O) (N : ℕ)
    (unit : ‖(N:L)‖ = 1) (ball : ∀ x : L, ‖x‖ ≤ 1 ↔ ∃ a : O, algebraMap O L a = x)
    (P : (W.map (algebraMap O L)).toAffine.Point) (hp : P ≠ 0) (kill : N • P = 0) :
    ∃ a : O, algebraMap O L a = affineCoords _ P false := by
  have integral (a : O) : ‖algebraMap O L a‖ ≤ 1 := (ball _).mpr ⟨a,rfl⟩
  exact (ball _).mp (torsion_long_integral (W.map (algebraMap O L)).toAffine
    (integral W.a₁) (integral W.a₂) (integral W.a₃) (integral W.a₄) (integral W.a₆)
    P hp N kill unit)
#print axioms manyTorsionIntegral
end Q484.CrystalFull
