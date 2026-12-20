import Q484.CrystalFull.TransportPowerKillAutoLevel
namespace Q484.Crystal
universe u
set_option maxHeartbeats 7500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true

theorem transport_reference_layer {O k L : Type u} [CommRing O] [CommRing k] [CommRing L]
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
    let B := (traceCurveExtension A R).infinity b
    let C := (traceCurveExtension A R).affine e
    let D := (traceCurveExtension A R).affine d
    IsCoprime (traceFrobZ W) B ∧ IsCoprime (traceFrobY W * C) D ∧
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
      w.realized g (p^(n+1)) ∧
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


    := by
  intro R π I g W B C D
  letI : Algebra O R := (π.comp β).toAlgebra
  obtain ⟨ik,ir,_,sur,ker,nil,hn,_,comm⟩ := transport_level_compatible p n β (algebraMap O k) sur₀ ker₀
  letI := ik
  letI := ir
  obtain ⟨cp,cd,V,JW,U,S,inst0,inst1,inst2,inst3,inst4,inst5,inst6,inst7,inst8,inst9,inst10,inst11,inst12,inst13,inst14,inst15,inst16,inst17,inst18,inst19,inst20,inst21,inst22,inst23,inst24,inst25,inst26,inst27,inst28,inst29,inst30,inst31,inst32,inst33,inst34,inst35,inst36,inst37,inst38,inst39,inst40,w,gu,gv,hw,cu,xu,yu,cv,xv,yv⟩ :=
    transport_reference_auto_level (K:=L ⧸ Ideal.span {(p:L)}) (JW₁:=JW₁)
      g (p:R) rfl hp hn A comm sur nil (le_of_eq ker) b e d n₀ ov wl wr wh wu wv
  exact ⟨cp,cd,V,JW,U,S,inst0,inst1,inst2,inst3,inst4,inst5,inst6,inst7,inst8,inst9,inst10,inst11,inst12,inst13,inst14,inst15,inst16,inst17,inst18,inst19,inst20,inst21,inst22,inst23,inst24,inst25,inst26,inst27,inst28,inst29,inst30,inst31,inst32,inst33,inst34,inst35,inst36,inst37,inst38,inst39,inst40,w,gu,gv,hw,
    fun z => cu _ _ (comm z),xu,yu,fun z => cv _ _ (comm z),xv,yv⟩
#print axioms transport_reference_layer
end Q484.Crystal
