import Q484.CrystalFull.TransportArrowMergeRow20
import Q484.CrystalFull.TransportModelRead20
namespace Q484.Crystal
open KaehlerDifferential
universe u
variable (R : Type u) [CommRing R] {A B C T : Type u}
  [CommRing A] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra A B] [Algebra A C] [Algebra A T] [Algebra B T] [Algebra C T]
  [IsScalarTower R A B] [IsScalarTower R A C] [IsScalarTower R A T]
  [IsScalarTower R B T] [IsScalarTower R C T]
  [IsScalarTower A B T] [IsScalarTower A C T]
  (a b : A) (hab : IsCoprime a b)
  [IsLocalization.Away a B] [IsLocalization.Away b C]
  [IsLocalization.Away (a*b) T] [IsLocalization.Away (algebraMap A C a) T]
local notation "Ωm" => KaehlerDifferential.map R R
set_option maxHeartbeats 3000000
include hab in
theorem arrowMergeActual20 {W : WeierstrassCurve.Affine R} [W.IsElliptic]
    {L M J : Type u}
    (P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) B C T L M J)
    (i : L) (j : M) (v : R × R) :
    let u := P.oneMap i j ((traceTransportBasis W).vector v).val
    ∃ (s : B) (t : C) (w : Ω[A⁄R]),
      algebraMap B T s - algebraMap C T t = u.2 ∧
      Ωm A B w = u.1.1 - D R B s ∧ Ωm A C w = u.1.2 - D R C t ∧
      ∀ (s' : B) (t' : C) (w' : Ω[A⁄R]),
      algebraMap B T s' - algebraMap C T t' = u.2 →
      Ωm A B w' = u.1.1 - D R B s' → Ωm A C w' = u.1.2 - D R C t' →
      ∃! f : A, algebraMap A B f = s' - s ∧ algebraMap A C f = t' - t ∧
        w' = w - D R A f := by
  intro u
  apply arrowMergeRow20 R a b hab u.1.1 u.1.2 u.2
  have closed := (P.cycles i j ((traceTransportBasis W).vector v)).property
  change Ωm B T u.1.1 - Ωm C T u.1.2 - D R T u.2 = 0 at closed
  exact sub_eq_zero.mp closed
#print axioms arrowMergeActual20
end Q484.Crystal

