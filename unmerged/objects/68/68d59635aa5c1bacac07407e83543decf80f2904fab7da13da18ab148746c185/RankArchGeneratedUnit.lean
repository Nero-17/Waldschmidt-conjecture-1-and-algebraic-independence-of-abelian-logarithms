import Q484.HeightComplex.RankFrameImage
import Q484.HeightFull.MarkedOrbitLocalS
import Q484.HeightFull.MarkedOrbitLocalCast
namespace Q484.HeightFull
open Q484.Height
open scoped Classical
set_option maxHeartbeats 900000

theorem rankArchGeneratedUnit {I : Type} [LinearOrder I]
    (W : WeierstrassCurve.Affine ℤ) (hW : W.Δ ≠ 0) (L : Type) [Field L] [CharZero L]
    (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (nz : ∀ i, P i ≠ 0) (S : PairIndex I → ℚˣ)
    (hS : ∀ j, (S j : ℚ) = orbitSmallS P (markedOrbitS (W.map (Int.castRingHom ℚ))) j) :
    ∀ j, (orbitUnitCast L (S j) : L) =
      -2 * markedX (rankFrameImage W hW L (P j.val.2)) / markedY (rankFrameImage W hW L (P j.val.2)) := by
  intro j
  rw [orbitUnitCast_val,hS,orbitSmallS,markedOrbitS,WeierstrassCurve.map_b₂,
    rankFrameImage_X W hW L _ (nz _),rankFrameImage_Y W hW L _ (nz _)]
  rw [Rat.cast_div,Rat.cast_mul,Rat.cast_neg,Rat.cast_ofNat] <;> rfl
#print axioms rankArchGeneratedUnit
end Q484.HeightFull
