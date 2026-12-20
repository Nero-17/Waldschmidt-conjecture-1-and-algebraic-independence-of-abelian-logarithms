import Q484.CrystalFull.TransportPowerKillAutoLevel
import Q484.CrystalFull.TransportDoubleSource
import Q484.CrystalFull.TransportReferenceValue
namespace Q484.Crystal
universe u
set_option maxHeartbeats 7500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
def TransportReferenceTest {R O k L : Type u} [CommRing R] [CommRing O] [CommRing k] [CommRing L]
    [Algebra O k] [Algebra O R] (β : O →+* L) (π : L →+* R)
    (Y₀ : WeierstrassCurve.Affine O) [Y₀.IsElliptic]
    (E : WeierstrassCurve.Affine k) (b' : pdInfinityRing Y₀) (e' t' : Y₀.CoordinateRing)
    {U₁ V₁ : Type u} [CommRing U₁] [CommRing V₁]
    [Algebra E.CoordinateRing U₁] [Algebra (pdInfinityRing E) V₁]
    (wl : E.CoordinateRing →+* U₁) (wr : pdInfinityRing E →+* V₁)
    {I : Ideal R} (g : DividedPowers I) (p n : ℕ) (Q : Matrix (Fin 2) (Fin 2) R → Prop) : Prop :=
    let W := Y₀.map (algebraMap O R)
    ∀
   {V JW U S : Type u} [CommRing V] [CommRing JW]
  [CommRing U] [CommRing S]
  [Algebra R V] [Algebra R JW]
  [Algebra R U] [Algebra R S]
  [Algebra W.CoordinateRing JW] [Algebra (pdInfinityRing W) JW] [Algebra V JW] [Algebra (pdAffineIntersection W) JW] [Algebra (pdInfinityRing W) V]
  [IsScalarTower R W.CoordinateRing JW] [IsScalarTower R (pdInfinityRing W) JW] [IsScalarTower R V JW]
  [IsScalarTower R (pdAffineIntersection W) JW] [IsScalarTower R (pdInfinityRing W) V]
  [IsScalarTower W.CoordinateRing (pdAffineIntersection W) JW] [IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) JW] [IsScalarTower (pdInfinityRing W) V JW]
  [Algebra V S] [Algebra W.CoordinateRing S] [Algebra U S] [Algebra JW S] [Algebra W.CoordinateRing U]
  [IsScalarTower R V S] [IsScalarTower R W.CoordinateRing S] [IsScalarTower R U S]
  [IsScalarTower R JW S] [IsScalarTower R W.CoordinateRing U]
  [IsScalarTower V JW S] [IsScalarTower W.CoordinateRing JW S] [IsScalarTower W.CoordinateRing U S]
  (aW bW : (pdInfinityRing W)) (cW dW : W.CoordinateRing)
  [IsLocalization.Away aW (pdAffineIntersection W)] [IsLocalization.Away bW V]
  [IsLocalization.Away (aW*bW) JW] [IsLocalization.Away (algebraMap (pdInfinityRing W) V aW) JW]
  [IsLocalization.Away cW JW] [IsLocalization.Away dW U]
  [IsLocalization.Away (cW*dW) S] [IsLocalization.Away (algebraMap W.CoordinateRing U cW) S]
    (habW : IsCoprime aW bW) (hcdW : IsCoprime cW dW)

    {Lw Mw Jw : Type u}
    (w : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) U V S Lw Mw Jw)
    (iw : Lw) (jw : Mw) (realw : w.realized g (p^n)) 
    (ha' : aW = traceFrobZ W)
    (hb' : bW = (traceCurveExtension Y₀ R).infinity b')
    (hc' : cW = (traceCurveExtension Y₀ R).affine (traceFrobY Y₀ * e'))
    (hd' : dW = (traceCurveExtension Y₀ R).affine t')
    (gu : U₁ →+* U ⧸ (I.map (algebraMap R U))) (gv : V₁ →+* V ⧸ (I.map (algebraMap R V))),
    (∀ z, gu (algebraMap E.CoordinateRing U₁ (algebraMap k E.CoordinateRing (algebraMap O k z))) =
      Ideal.Quotient.mk _ (algebraMap R U (π (β z)))) →
    (∀ i, gu (algebraMap E.CoordinateRing U₁ (![traceFrobX E,traceFrobY E] i)) =
      Ideal.Quotient.mk _ (algebraMap W.CoordinateRing U (![traceFrobX W,traceFrobY W] i))) →
    (∀ i, gu (wl (![traceFrobX E,traceFrobY E] i)) =
      Ideal.Quotient.mk _ (w.left.f iw (![traceFrobX W,traceFrobY W] i))) →
    (∀ z, gv (algebraMap (pdInfinityRing E) V₁ (algebraMap k (pdInfinityRing E) (algebraMap O k z))) =
      Ideal.Quotient.mk _ (algebraMap R V (π (β z)))) →
    (∀ i, gv (algebraMap (pdInfinityRing E) V₁ (![traceFrobT E,traceFrobZ E] i)) =
      Ideal.Quotient.mk _ (algebraMap (pdInfinityRing W) V (![traceFrobT W,traceFrobZ W] i))) →
    (∀ i, gv (wr (![traceFrobT E,traceFrobZ E] i)) =
      Ideal.Quotient.mk _ (w.right.f jw (![traceFrobT W,traceFrobZ W] i))) →
    Q
      (transportLiftMatrix (traceTransportBasis W).equiv
        ((traceTransportBasis W).equiv.trans (transportDoubleRefine R W.CoordinateRing (pdInfinityRing W)
          (pdAffineIntersection W) V JW U S aW bW cW dW habW hcdW))
        (w.homologyMap iw jw))


theorem transport_reference_choose {R O k L : Type u} [CommRing R] [CommRing O] [CommRing k] [CommRing L]
    [Algebra O k] [Algebra O R] (β : O →+* L) (π : L →+* R)
    (A : WeierstrassCurve.Affine O) [A.IsElliptic]
    (b : pdInfinityRing A) (e d : A.CoordinateRing)
    {U₁ V₁ : Type u} [CommRing U₁] [CommRing V₁]
    [Algebra (A.map (algebraMap O k)).CoordinateRing U₁] [Algebra (pdInfinityRing (A.map (algebraMap O k))) V₁]
    (wl : (A.map (algebraMap O k)).CoordinateRing →+* U₁) (wr : pdInfinityRing (A.map (algebraMap O k)) →+* V₁)
    {I : Ideal R} (g : DividedPowers I) (p n : ℕ) :
    let W := A.map (algebraMap O R)
    let B := (traceCurveExtension A R).infinity b
    let C := (traceCurveExtension A R).affine e
    let D := (traceCurveExtension A R).affine d
    (IsCoprime (traceFrobZ W) B ∧ IsCoprime (traceFrobY W * C) D ∧
    ∃ (V JW U S : Type u) (_ : CommRing V) (_ : CommRing JW) (_ : CommRing U) (_ : CommRing S)
   (_ : Algebra R V) (_ : Algebra R JW) (_ : Algebra R U) (_ : Algebra R S)
   (_ : Algebra W.CoordinateRing JW) (_ : Algebra (pdInfinityRing W) JW) (_ : Algebra V JW)
   (_ : Algebra (pdAffineIntersection W) JW) (_ : Algebra (pdInfinityRing W) V)
   (_ : IsScalarTower R V JW) (_ : IsScalarTower R W.CoordinateRing JW) (_ : IsScalarTower R (pdInfinityRing W) JW) (_ : IsScalarTower R (pdAffineIntersection W) JW) (_ : IsScalarTower R (pdInfinityRing W) V)
   (_ : IsScalarTower W.CoordinateRing (pdAffineIntersection W) JW)
   (_ : IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) JW) (_ : IsScalarTower (pdInfinityRing W) V JW)
   (_ : Algebra V S) (_ : Algebra W.CoordinateRing S) (_ : Algebra U S) (_ : Algebra JW S) (_ : Algebra W.CoordinateRing U)
   (_ : IsScalarTower R V S) (_ : IsScalarTower R W.CoordinateRing S) (_ : IsScalarTower R U S)
   (_ : IsScalarTower R JW S) (_ : IsScalarTower R W.CoordinateRing U)
   (_ : IsScalarTower V JW S) (_ : IsScalarTower W.CoordinateRing JW S) (_ : IsScalarTower W.CoordinateRing U S)
   (_ : IsLocalization.Away (traceFrobZ W * B) JW) (_ : IsLocalization.Away (algebraMap (pdInfinityRing W) V (traceFrobZ W)) JW) (_ : IsLocalization.Away (traceFrobY W * C) JW) (_ : IsLocalization.Away (algebraMap W.CoordinateRing U (traceFrobY W * C)) S) (_ : IsLocalization.Away B V) (_ : IsLocalization.Away D U) (_ : IsLocalization.Away ((traceFrobY W * C)*D) S),
    ∃ (w : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
        U V S PUnit.{u+1} PUnit.{u+1} (ULift.{u} Bool))
      (gu : U₁ →+* U ⧸ (I.map (algebraMap R U))) (gv : V₁ →+* V ⧸ (I.map (algebraMap R V))),
      w.realized g (p^n) ∧
      (∀ z,
        gu (algebraMap (A.map (algebraMap O k)).CoordinateRing U₁ (algebraMap k (A.map (algebraMap O k)).CoordinateRing (algebraMap O k z))) = Ideal.Quotient.mk _ (algebraMap R U (π (β z)))) ∧
      (∀ i, gu (algebraMap (A.map (algebraMap O k)).CoordinateRing U₁ (![traceFrobX (A.map (algebraMap O k)),traceFrobY (A.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (algebraMap W.CoordinateRing U (![traceFrobX W,traceFrobY W] i))) ∧
      (∀ i, gu (wl (![traceFrobX (A.map (algebraMap O k)),traceFrobY (A.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (w.left.f PUnit.unit (![traceFrobX W,traceFrobY W] i))) ∧
      (∀ z,
        gv (algebraMap (pdInfinityRing (A.map (algebraMap O k))) V₁ (algebraMap k (pdInfinityRing (A.map (algebraMap O k))) (algebraMap O k z))) = Ideal.Quotient.mk _ (algebraMap R V (π (β z)))) ∧
      (∀ i, gv (algebraMap (pdInfinityRing (A.map (algebraMap O k))) V₁ (![traceFrobT (A.map (algebraMap O k)),traceFrobZ (A.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (algebraMap (pdInfinityRing W) V (![traceFrobT W,traceFrobZ W] i))) ∧
      (∀ i, gv (wr (![traceFrobT (A.map (algebraMap O k)),traceFrobZ (A.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (w.right.f PUnit.unit (![traceFrobT W,traceFrobZ W] i)))



    ) → ∃ M : {T // TransportReferenceValue g p n W T}, ∀ Q : Matrix (Fin 2) (Fin 2) R → Prop,
      TransportReferenceTest β π A (A.map (algebraMap O k)) b e d wl wr g p n Q → Q M.val := by
  intro W B C D data
  letI := trace_transport_overlap_localization W
  obtain ⟨cp,cd,rest⟩ := data
  refine rest.elim fun V rest => ?_
  refine rest.elim fun JW rest => ?_
  refine rest.elim fun U rest => ?_
  refine rest.elim fun S rest => ?_
  refine rest.elim fun inst0 rest => ?_
  refine rest.elim fun inst1 rest => ?_
  refine rest.elim fun inst2 rest => ?_
  refine rest.elim fun inst3 rest => ?_
  refine rest.elim fun inst4 rest => ?_
  refine rest.elim fun inst5 rest => ?_
  refine rest.elim fun inst6 rest => ?_
  refine rest.elim fun inst7 rest => ?_
  refine rest.elim fun inst8 rest => ?_
  refine rest.elim fun inst9 rest => ?_
  refine rest.elim fun inst10 rest => ?_
  refine rest.elim fun inst11 rest => ?_
  refine rest.elim fun inst12 rest => ?_
  refine rest.elim fun inst13 rest => ?_
  refine rest.elim fun inst14 rest => ?_
  refine rest.elim fun inst15 rest => ?_
  refine rest.elim fun inst16 rest => ?_
  refine rest.elim fun inst17 rest => ?_
  refine rest.elim fun inst18 rest => ?_
  refine rest.elim fun inst19 rest => ?_
  refine rest.elim fun inst20 rest => ?_
  refine rest.elim fun inst21 rest => ?_
  refine rest.elim fun inst22 rest => ?_
  refine rest.elim fun inst23 rest => ?_
  refine rest.elim fun inst24 rest => ?_
  refine rest.elim fun inst25 rest => ?_
  refine rest.elim fun inst26 rest => ?_
  refine rest.elim fun inst27 rest => ?_
  refine rest.elim fun inst28 rest => ?_
  refine rest.elim fun inst29 rest => ?_
  refine rest.elim fun inst30 rest => ?_
  refine rest.elim fun inst31 rest => ?_
  refine rest.elim fun inst32 rest => ?_
  refine rest.elim fun inst33 rest => ?_
  refine rest.elim fun inst34 rest => ?_
  refine rest.elim fun inst35 rest => ?_
  refine rest.elim fun inst36 rest => ?_
  refine rest.elim fun inst37 rest => ?_
  refine rest.elim fun inst38 rest => ?_
  refine rest.elim fun inst39 rest => ?_
  refine rest.elim fun inst40 rest => ?_
  refine rest.elim fun w rest => ?_
  refine rest.elim fun gu rest => ?_
  refine rest.elim fun gv rest => ?_

  obtain ⟨hw,cu,xu,yu,cv,xv,yv⟩ := rest
  have hc : traceFrobY W * C = (traceCurveExtension A R).affine (traceFrobY A * e) := by
    rw [map_mul,(traceCurveExtension A R).y]
  refine ⟨⟨transportLiftMatrix (traceTransportBasis W).equiv
        ((traceTransportBasis W).equiv.trans (transportDoubleRefine R W.CoordinateRing (pdInfinityRing W)
          (pdAffineIntersection W) V JW U S (traceFrobZ W) B (traceFrobY W * C) D cp cd))
        (w.homologyMap PUnit.unit PUnit.unit),
      .mk (JW:=JW) (traceFrobZ W) B (traceFrobY W * C) D cp cd w PUnit.unit PUnit.unit hw⟩,?_⟩
  intro Q test
  exact test (JW:=JW) (traceFrobZ W) B (traceFrobY W * C) D cp cd w
      PUnit.unit PUnit.unit hw rfl rfl hc rfl gu gv cu xu yu cv xv yv
#print axioms transport_reference_choose
end Q484.Crystal
