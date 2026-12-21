import Q484.Curve.RR00ChartIso
import Q484.Curve.BasicOpenAnalytic
import Q484.Curve.GenericAffinePoint

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Geometry Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem sectionTwelveChartDerivationN7 {F R L : Type} [Field F] [CharZero F]
    [CommRing R] [IsDomain R] [Algebra F R] [NontriviallyNormedField L] [Algebra F L]
    (x : R →ₐ[F] L) (hk : Algebra.trdeg F (FractionRing R) ≤ 1)
    (t : R) (ht : Transcendental F (x t)) (b : R) (hb : b ≠ 0) :
    let U := PrimeSpectrum.basicOpen b
    letI : Algebra F Γ(Spec (.of R), U) := sectionAlgebra (A := Over.mk (chartBase F R)) U
    letI := basicOpenDomain b hb
    let K := FractionRing Γ(Spec (.of R), U)
    Algebra.trdeg F K ≤ 1 ∧ ∃ D : Derivation F K K,
      D (algebraMap Γ(Spec (.of R), U) K (affineConst U t)) = 1 := by
  exact rr00ChartIso x hk t ht b hb

#print axioms sectionTwelveChartDerivationN7
end Q484.Curve
