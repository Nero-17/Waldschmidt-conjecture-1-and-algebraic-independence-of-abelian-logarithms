import Q484.Crystal.ExceptionNeroCupN7Top
import Q484.Crystal.ExceptionNeroCupN7Layer
import Q484.Crystal.TraceTransportRealized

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
theorem cupN7_cover {L N A : Type*} {J : Ideal R} {n : ℕ}
    (Q : PrimitiveCover R M.CoordinateRing (pdInfinityRing M) S U V T L N A)
    (i : L) (j : N) (g : DividedPowers J) (real : Q.realized g n)
    (nil : ∀ t ∈ J.map (algebraMap R T), IsNilpotent t)
    (a : Uˣ) (c : Vˣ)
    (cong : Q.both.f (Q.l i) (pdLocY M S) * algebraMap V T (c : V) -
      pdLocY W T * algebraMap U T (a : U) ∈ J.map (algebraMap R T)) :
    ∃ δ : Derivation R T T,
      δ.liftKaehlerDifferential (KaehlerDifferential.map R R U T
        (traceTransportBasis W).ω.val.1.1) = 1 ∧
      (∀ t, (traceTransportBasis W).transportResidue (δ t) = 0) ∧
      -3 * cupN7Top (traceTransportBasis W) δ Q i (traceTransportBasis M).ω.val.1.1
        (traceTransportBasis M).η.val.2 = -3 := by
  obtain ⟨δ,ω,v,canon,left,right,glue,normal,_,ex,_,_⟩ :=
    transport_curve_canonical_generator W
  obtain ⟨_,ωM,vM,canonM,_,_,glueM,_,_,_,_,_⟩ := transport_curve_canonical_generator M
  subst ω
  subst ωM
  refine ⟨δ,normal,ex,?_⟩
  obtain ⟨I,h,_,_,eq,hg,⟨P⟩⟩ := real.2.2
  have bd := cupN7_boundary (traceTransportBasis W) δ Q i j _
    v (traceTransportBasis M).ω.val.1.1 vM ex left right glueM glue normal
  obtain ⟨_,hy⟩ := trace_transport_overlap_coordinates M
  refine cupN7_layer W M h g hg (by rw [eq]; exact nil) _ bd
    _ (Q.both.f (Q.l i) (pdInfZ M S)) (by rw [← map_mul,hy,map_one]) a c cong ?_
  intro d e hd he _ _ _ _
  have er := congrArg δ.liftKaehlerDifferential (hd (Q.both.f (Q.l i) (pdLocY M S)))
  rw [map_smul,normal,smul_eq_mul,mul_one,δ.liftKaehlerDifferential_comp_D] at er
  have pair := P.pair (Q.l i) (pdInfZ M S) (pdLocY M S)
  rw [← P.ef] at pair
  change (traceTransportBasis W).transportResidue
    (δ.liftKaehlerDifferential (Q.both.pull (Q.l i)
      ((pdInfZ M S * e (pdLocY M S)) • KaehlerDifferential.map R R M.CoordinateRing S
        (traceTransportBasis M).ω.val.1.1))) = _
  rw [mul_smul,he,pair,map_smul δ.liftKaehlerDifferential,
    δ.liftKaehlerDifferential_comp_D,smul_eq_mul,er]

end Q484.Crystal.NeroFirstCopy
