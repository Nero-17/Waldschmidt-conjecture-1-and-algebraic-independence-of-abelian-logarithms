import Q484.Crystal.ExceptionNeroCupYMod23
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
theorem cupDetMod23 {L N A : Type*} {J : Ideal R} {n : ℕ}
    (Q : PrimitiveCover R M.CoordinateRing (pdInfinityRing M) S U V T L N A)
    (i : L) (j : N) (g : DividedPowers J) (real : Q.realized g n)
    (nil : ∀ t ∈ J.map (algebraMap R T), IsNilpotent t)
    (v : Rˣ) (h₂ : IsUnit (2 : R))
    (w₁ : W.a₁ ∈ J) (w₃ : W.a₃ ∈ J) (m₁ : M.a₁ ∈ J) (m₃ : M.a₃ ∈ J)
    (x r s t : T)
    (hy : let q := Ideal.Quotient.mk (J.map (algebraMap R T))
          q (Q.both.f (Q.l i) (pdLocY M S)) =
            q (algebraMap R T (v : R))^3*q (pdLocY W T) +
              q s*q (algebraMap R T (v : R))^2*q (x)+q t)
    (hs : let q := Ideal.Quotient.mk (J.map (algebraMap R T))
          2*q s+q (algebraMap R T M.a₁) =
            q (algebraMap R T (v : R))*q (algebraMap R T W.a₁))
    (ht : let q := Ideal.Quotient.mk (J.map (algebraMap R T))
          2*q t+q (algebraMap R T M.a₁)*q r+q (algebraMap R T M.a₃) =
            q (algebraMap R T (v : R))^3*q (algebraMap R T W.a₃))
    (b d : R × R)
    (one : Q.homologyMap i j ((traceTransportBasis M).equiv (1,0)) = (traceTransportBasis W).equiv b)
    (two : Q.homologyMap i j ((traceTransportBasis M).equiv (0,1)) = (traceTransportBasis W).equiv d) :

    -3 * (b.1*d.2 - b.2*d.1) = -3 := by
  exact cupN7_det W M Q i j g real nil
    (Units.map (algebraMap R U).toMonoidHom (v^3)) 1
    (cupYMod23_transition W M J Q i v h₂ w₁ w₃ m₁ m₃ x r s t hy hs ht) b d one two

#print axioms cupDetMod23
end Q484.Crystal.NeroFirstCopy
