import Q484.CrystalFull.TransportLiftSquareReferenceLayer
import Q484.CrystalFull.TransportDoubleSource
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

theorem transport_reference_witness {O k L : Type u} [CommRing O] [CommRing k] [CommRing L]
    [Algebra O k] {p : ℕ} (hp : p.Prime) (n : ℕ) (β : O →+* L)
    (sur₀ : Function.Surjective (algebraMap O k))
    (ker₀ : RingHom.ker (algebraMap O k) = Ideal.span {(p:O)})
    (A : WeierstrassCurve.Affine O) [A.IsElliptic]
    (b : pdInfinityRing A) (e d : A.CoordinateRing) (n₀ : ℕ)
    (ov : ReferenceOpen (A.map (algebraMap O k)) ((traceCurveExtension A k).infinity b)
      ((traceCurveExtension A k).affine e) ((traceCurveExtension A k).affine d) n₀)
   {V₁ JW₁ U₁ S₁ : Type u} [CommRing V₁] [CommRing JW₁]
  [CommRing U₁] [CommRing S₁]
  [Algebra k V₁] [Algebra k JW₁]
  [Algebra k U₁] [Algebra k S₁]
  [Algebra (A.map (algebraMap O k)).CoordinateRing JW₁] [Algebra (pdInfinityRing (A.map (algebraMap O k))) JW₁] [Algebra V₁ JW₁] [Algebra (pdAffineIntersection (A.map (algebraMap O k))) JW₁] [Algebra (pdInfinityRing (A.map (algebraMap O k))) V₁]
  [IsScalarTower k (A.map (algebraMap O k)).CoordinateRing JW₁] [IsScalarTower k (pdInfinityRing (A.map (algebraMap O k))) JW₁] [IsScalarTower k V₁ JW₁]
  [IsScalarTower k (pdAffineIntersection (A.map (algebraMap O k))) JW₁] [IsScalarTower k (pdInfinityRing (A.map (algebraMap O k))) V₁]
  [IsScalarTower (A.map (algebraMap O k)).CoordinateRing (pdAffineIntersection (A.map (algebraMap O k))) JW₁] [IsScalarTower (pdInfinityRing (A.map (algebraMap O k))) (pdAffineIntersection (A.map (algebraMap O k))) JW₁] [IsScalarTower (pdInfinityRing (A.map (algebraMap O k))) V₁ JW₁]
  [Algebra V₁ S₁] [Algebra (A.map (algebraMap O k)).CoordinateRing S₁] [Algebra U₁ S₁] [Algebra JW₁ S₁] [Algebra (A.map (algebraMap O k)).CoordinateRing U₁]
  [IsScalarTower k V₁ S₁] [IsScalarTower k (A.map (algebraMap O k)).CoordinateRing S₁] [IsScalarTower k U₁ S₁]
  [IsScalarTower k JW₁ S₁] [IsScalarTower k (A.map (algebraMap O k)).CoordinateRing U₁]
  [IsScalarTower V₁ JW₁ S₁] [IsScalarTower (A.map (algebraMap O k)).CoordinateRing JW₁ S₁] [IsScalarTower (A.map (algebraMap O k)).CoordinateRing U₁ S₁]


    [IsLocalization.Away ((traceCurveExtension A k).affine d) U₁]
    [IsLocalization.Away ((traceCurveExtension A k).infinity b) V₁]
    [IsLocalization.Away ((traceFrobY (A.map (algebraMap O k)) * (traceCurveExtension A k).affine e)*
      (traceCurveExtension A k).affine d) S₁]
    (wl : (A.map (algebraMap O k)).CoordinateRing →ₐ[k] U₁) (wr : pdInfinityRing (A.map (algebraMap O k)) →ₐ[k] V₁)
    (wh : pdAffineIntersection (A.map (algebraMap O k)) →ₐ[k] S₁)
    (wu : ∀ x, wh (algebraMap (A.map (algebraMap O k)).CoordinateRing (pdAffineIntersection (A.map (algebraMap O k))) x) = algebraMap U₁ S₁ (wl x))
    (wv : ∀ x, wh (traceTransportOverlapMap (A.map (algebraMap O k)) x) = algebraMap V₁ S₁ (wr x)) :

    let R := L ⧸ (Ideal.span {(p:L)})^(n+1)
    let π := Ideal.Quotient.mk ((Ideal.span {(p:L)})^(n+1))
    letI : Algebra O R := (π.comp β).toAlgebra
    let I := Ideal.span {(p:R)}
    ∀ g : DividedPowers I,
    let W := A.map (algebraMap O R)

    ∀ (A₁ A₂ : WeierstrassCurve.Affine R) [A₁.IsElliptic] [A₂.IsElliptic]
      (q : ℕ) (D₁ D₂ : Matrix (Fin 2) (Fin 2) R),
    TransportReferenceTest β π A (A.map (algebraMap O k)) b e d wl.toRingHom wr.toRingHom g p (n+1)
      (TransportDoubleSource g (n+1) A₁ W p q D₁) →
    TransportReferenceTest β π A (A.map (algebraMap O k)) b e d wl.toRingHom wr.toRingHom g p (n+1)
      (TransportDoubleSource g (n+1) A₂ W p q D₂) →
    ∃ M, TransportDoubleSource g (n+1) A₁ W p q D₁ M ∧
      TransportDoubleSource g (n+1) A₂ W p q D₂ M := by
  intro R π I g W A₁ A₂ _ _ q D₁ D₂ firstTest secondTest
  letI : Algebra O R := (π.comp β).toAlgebra
  letI := trace_transport_overlap_localization W
  let B := (traceCurveExtension A R).infinity b
  let C := (traceCurveExtension A R).affine e
  let D := (traceCurveExtension A R).affine d
  obtain ⟨cp,cd,V,JW,U,S,inst0,inst1,inst2,inst3,inst4,inst5,inst6,inst7,inst8,inst9,inst10,inst11,inst12,inst13,inst14,inst15,inst16,inst17,inst18,inst19,inst20,inst21,inst22,inst23,inst24,inst25,inst26,inst27,inst28,inst29,inst30,inst31,inst32,inst33,inst34,inst35,inst36,inst37,inst38,inst39,inst40,w,gu,gv,hw,cu,xu,yu,cv,xv,yv⟩ :=
    transport_reference_layer (JW₁:=JW₁) hp n β sur₀ ker₀ A b e d n₀ ov wl wr wh wu wv g
  have hc : traceFrobY W * C = (traceCurveExtension A R).affine (traceFrobY A * e) := by
    rw [map_mul,(traceCurveExtension A R).y]
  exact ⟨_,firstTest (JW:=JW) (traceFrobZ W) B (traceFrobY W * C) D cp cd w
      PUnit.unit PUnit.unit hw rfl rfl hc rfl gu gv cu xu yu cv xv yv,
    secondTest (JW:=JW) (traceFrobZ W) B (traceFrobY W * C) D cp cd w
      PUnit.unit PUnit.unit hw rfl rfl hc rfl gu gv cu xu yu cv xv yv⟩
#print axioms transport_reference_witness
end Q484.Crystal
