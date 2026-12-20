import Q484.CrystalFull.TransportTorsorFrob22
namespace Q484.CrystalFull
open Q484.Crystal
universe u
set_option maxHeartbeats 4600000
theorem torsorFrobTwo22 {R : Type u} [CommRing R] (W A : WeierstrassCurve.Affine R) [W.IsElliptic] [A.IsElliptic]
    {I : Ideal R} {g : DividedPowers I} {N q : ℕ}
    (P : TraceFrobAction g N A W q)
    (Q : TraceFrobAction g N A W q) :
    ∃ (M : Ideal (pdAffineIntersection A)) (e : DividedPowers M) (pos : 0 < N) (ht : (N : pdAffineIntersection A) = 0)
      (F : TracePathAtlas R (pdAffineIntersection A) (pdAffineIntersection W) M N (ULift.{u} (Fin 4))),
      M = I.map (algebraMap R (pdAffineIntersection A)) ∧ g.IsDPMorphism e (algebraMap R (pdAffineIntersection A)) ∧
      F.f ⟨0⟩ = (P.cover.both.f (P.cover.l P.start)) ∧ F.f ⟨1⟩ = (P.cover.both.f (P.cover.r P.stop)) ∧
      F.f ⟨2⟩ = Q.cover.both.f (Q.cover.l Q.start) ∧ F.f ⟨3⟩ = Q.cover.both.f (Q.cover.r Q.stop) ∧
      ∀ v : R × R, let z := ((traceTransportBasis W).vector v).val
                   let η := KaehlerDifferential.map R R W.CoordinateRing (pdAffineIntersection W) z.1.1
                   let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
                   (Q.cover.oneMap Q.start Q.stop z).2 - (P.cover.oneMap P.start P.stop z).2 =
                     F.integral e pos ht ⟨0⟩ ⟨2⟩ η - F.integral e pos ht ⟨1⟩ ⟨3⟩ ω := by
  apply torsorFrobCompare22 W A P Q.cover Q.real (AlgHom.id R (pdAffineIntersection A)) Q.start Q.stop
  let α := IsScalarTower.toAlgHom R A.CoordinateRing (pdAffineIntersection A)
  have push {x y : A.CoordinateRing} (h : Ideal.Quotient.mk (I.map (algebraMap R A.CoordinateRing)) y =
      Ideal.Quotient.mk (I.map (algebraMap R A.CoordinateRing)) (x^q)) :
      Ideal.Quotient.mk (I.map (algebraMap R (pdAffineIntersection A))) (α y) =
      Ideal.Quotient.mk (I.map (algebraMap R (pdAffineIntersection A))) ((α x)^q) := by
    simpa only [pow_zero,pow_one,zero_add] using
      trace_transport_frob_compose_power I q 0 1 α (α x) x y (by simp) (by simpa using h)
  constructor
  · rw [(Q.affine Q.start).1]
    exact push Q.start.property.2.1
  · rw [(Q.affine Q.start).2]
    exact push Q.start.property.2.2
#print axioms torsorFrobTwo22
end Q484.CrystalFull
