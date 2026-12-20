import Q484.Crystal.ExceptionNeroCupN7Det
namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve KaehlerDifferential
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (M : WeierstrassCurve.Affine R) [M.IsElliptic]
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "V" => pdInfinityRing W
local notation "T" => pdAffineIntersection W
local notation "S" => pdAffineIntersection M

set_option maxHeartbeats 9000000
theorem cupN7_scale {L N A : Type*} {J : Ideal R} {n : ℕ}
    (Q : PrimitiveCover R M.CoordinateRing (pdInfinityRing M) S U V T L N A)
    (i : L) (j : N) (g : DividedPowers J) (real : Q.realized g n)
    (nil : ∀ t ∈ J.map (algebraMap R T), IsNilpotent t)
    (a : Rˣ)
    (cong : Q.both.f (Q.l i) (pdLocY M S) -
      pdLocY W T * algebraMap R T (a : R) ∈ J.map (algebraMap R T))
    (b d : R × R)
    (one : Q.homologyMap i j ((traceTransportBasis M).equiv (1,0)) = (traceTransportBasis W).equiv b)
    (two : Q.homologyMap i j ((traceTransportBasis M).equiv (0,1)) = (traceTransportBasis W).equiv d) :

    -3 * (b.1*d.2 - b.2*d.1) = -3 := by
  refine cupN7_det W M Q i j g real nil (Units.map (algebraMap R U).toMonoidHom a)
    1 ?_ b d one two
  change Q.both.f (Q.l i) (pdLocY M S) * algebraMap V T 1 -
    pdLocY W T * algebraMap U T (algebraMap R U (a : R)) ∈ J.map (algebraMap R T)
  rw [map_one,mul_one,← IsScalarTower.algebraMap_apply]
  exact cong

end Q484.Crystal.NeroFirstCopy
