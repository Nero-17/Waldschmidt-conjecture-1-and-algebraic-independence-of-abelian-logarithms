import Q484.CrystalFull.TransportTorsorBaseMap24
import Q484.CrystalFull.TransportTorsorArmRead24
namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial Filter IsLocalRing
universe u
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency true

theorem torsorArmBase24 {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] {I : Ideal R'}
    {F W₀ : WeierstrassCurve.Affine R'} [F.IsElliptic] [W₀.IsElliptic]
    {M N : Type u} [CommRing M] [CommRing N] [Algebra R' M] [Algebra R' N]
    [Algebra W₀.CoordinateRing M] [Algebra (pdInfinityRing W₀) N]
    (aW bW : pdInfinityRing W₀) (cW dW : W₀.CoordinateRing)
    (refL : F.CoordinateRing →ₐ[R'] M) (refJ : pdInfinityRing F →ₐ[R'] N)
    (power : ℕ) (u v : Fin 4 → MvPolynomial (Fin 2) R')
  (E W : WeierstrassCurve.Affine R) [E.IsElliptic] [W.IsElliptic]


   {V S U H : Type u} [CommRing V] [CommRing S]
  [CommRing U] [CommRing H]
  [Algebra R V] [Algebra R S]
  [Algebra R U] [Algebra R H]
  [Algebra (WeierstrassCurve.Affine.CoordinateRing E) S] [Algebra (pdInfinityRing E) S] [Algebra V S] [Algebra (pdAffineIntersection E) S] [Algebra (pdInfinityRing E) V]
  [IsScalarTower R (WeierstrassCurve.Affine.CoordinateRing E) S] [IsScalarTower R (pdInfinityRing E) S] [IsScalarTower R V S]
  [IsScalarTower R (pdAffineIntersection E) S] [IsScalarTower R (pdInfinityRing E) V]
  [IsScalarTower (WeierstrassCurve.Affine.CoordinateRing E) (pdAffineIntersection E) S] [IsScalarTower (pdInfinityRing E) (pdAffineIntersection E) S] [IsScalarTower (pdInfinityRing E) V S]
  [Algebra V H] [Algebra (WeierstrassCurve.Affine.CoordinateRing E) H] [Algebra U H] [Algebra S H] [Algebra (WeierstrassCurve.Affine.CoordinateRing E) U]
  [IsScalarTower R V H] [IsScalarTower R (WeierstrassCurve.Affine.CoordinateRing E) H] [IsScalarTower R U H]
  [IsScalarTower R S H] [IsScalarTower R (WeierstrassCurve.Affine.CoordinateRing E) U]
  [IsScalarTower V S H] [IsScalarTower (WeierstrassCurve.Affine.CoordinateRing E) S H] [IsScalarTower (WeierstrassCurve.Affine.CoordinateRing E) U H]
  (a b : (pdInfinityRing E)) (c d : (WeierstrassCurve.Affine.CoordinateRing E))
  [IsLocalization.Away a (pdAffineIntersection E)] [IsLocalization.Away b V]
  [IsLocalization.Away (a*b) S] [IsLocalization.Away (algebraMap (pdInfinityRing E) V a) S]
  [IsLocalization.Away c S] [IsLocalization.Away d U]
  [IsLocalization.Away (c*d) H] [IsLocalization.Away (algebraMap (WeierstrassCurve.Affine.CoordinateRing E) U c) H]
   {V' S' U' H' : Type u} [CommRing V'] [CommRing S']
  [CommRing U'] [CommRing H']
  [Algebra R' V'] [Algebra R' S'] [Algebra R' U'] [Algebra R' H']
  [Algebra (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) S'] [Algebra (pdInfinityRing (E.map (algebraMap R R'))) S'] [Algebra V' S'] [Algebra (pdAffineIntersection (E.map (algebraMap R R'))) S'] [Algebra (pdInfinityRing (E.map (algebraMap R R'))) V']
  [IsScalarTower R' (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) S'] [IsScalarTower R' (pdInfinityRing (E.map (algebraMap R R'))) S'] [IsScalarTower R' V' S']
  [IsScalarTower R' (pdAffineIntersection (E.map (algebraMap R R'))) S'] [IsScalarTower R' (pdInfinityRing (E.map (algebraMap R R'))) V']
  [IsScalarTower (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) (pdAffineIntersection (E.map (algebraMap R R'))) S'] [IsScalarTower (pdInfinityRing (E.map (algebraMap R R'))) (pdAffineIntersection (E.map (algebraMap R R'))) S'] [IsScalarTower (pdInfinityRing (E.map (algebraMap R R'))) V' S']
  [Algebra V' H'] [Algebra (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) H'] [Algebra U' H'] [Algebra S' H'] [Algebra (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) U']
  [IsScalarTower R' V' H'] [IsScalarTower R' (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) H'] [IsScalarTower R' U' H']
  [IsScalarTower R' S' H'] [IsScalarTower R' (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) U']
  [IsScalarTower V' S' H'] [IsScalarTower (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) S' H'] [IsScalarTower (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) U' H']
  (a' b' : (pdInfinityRing (E.map (algebraMap R R')))) (c' d' : (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))))
  [IsLocalization.Away a' (pdAffineIntersection (E.map (algebraMap R R')))] [IsLocalization.Away b' V']
  [IsLocalization.Away (a'*b') S'] [IsLocalization.Away (algebraMap (pdInfinityRing (E.map (algebraMap R R'))) V' a') S']
  [IsLocalization.Away c' S'] [IsLocalization.Away d' U']
  [IsLocalization.Away (c'*d') H'] [IsLocalization.Away (algebraMap (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) U' c') H']
  
  [Algebra R U'] [Algebra R V'] [Algebra R H']
  [IsScalarTower R R' U'] [IsScalarTower R R' V'] [IsScalarTower R R' H']
    (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (hab' : IsCoprime a' b') (hcd' : IsCoprime c' d')
    (f : (WeierstrassCurve.Affine.CoordinateRing W) →ₐ[R] U) (g : (pdInfinityRing W) →ₐ[R] V) (h : (pdAffineIntersection W) →ₐ[R] H)
    (hf : ∀ x, h (algebraMap (WeierstrassCurve.Affine.CoordinateRing W) (pdAffineIntersection W) x) = algebraMap U H (f x))
    (hg : ∀ y, h (algebraMap (pdInfinityRing W) (pdAffineIntersection W) y) = algebraMap V H (g y))
    (hb : (traceCurveExtension E R').infinity b = b')
    (hc : (traceCurveExtension E R').affine c = c')
    (hd : (traceCurveExtension E R').affine d = d')
    (haA : eval₂ (algebraMap R' (pdInfinityRing (E.map (algebraMap R R')))) ![traceFrobT (E.map (algebraMap R R')),traceFrobZ (E.map (algebraMap R R'))] (u 0) = a')
    (haW : eval₂ (algebraMap R' (pdInfinityRing W₀)) ![traceFrobT W₀,traceFrobZ W₀] (v 0) = aW)
    (hbA : eval₂ (algebraMap R' (pdInfinityRing (E.map (algebraMap R R')))) ![traceFrobT (E.map (algebraMap R R')),traceFrobZ (E.map (algebraMap R R'))] (u 1) = b')
    (hbW : eval₂ (algebraMap R' (pdInfinityRing W₀)) ![traceFrobT W₀,traceFrobZ W₀] (v 1) = bW)
    (hcA : eval₂ (algebraMap R' (E.map (algebraMap R R')).CoordinateRing) ![traceFrobX (E.map (algebraMap R R')),traceFrobY (E.map (algebraMap R R'))] (u 2) = c')
    (hcW : eval₂ (algebraMap R' W₀.CoordinateRing) ![traceFrobX W₀,traceFrobY W₀] (v 2) = cW)
    (hdA : eval₂ (algebraMap R' (E.map (algebraMap R R')).CoordinateRing) ![traceFrobX (E.map (algebraMap R R')),traceFrobY (E.map (algebraMap R R'))] (u 3) = d')
    (hdW : eval₂ (algebraMap R' W₀.CoordinateRing) ![traceFrobX W₀,traceFrobY W₀] (v 3) = dW)
    {k K D P Q : Type u} [CommRing k] [CommRing K] [CommRing D] [CommRing P] [CommRing Q]
    [Algebra k P] [Algebra k Q] [Algebra k K] [Algebra R' K]
    (A₀ B₀ : WeierstrassCurve.Affine k) [Algebra A₀.CoordinateRing P] [Algebra (pdInfinityRing A₀) Q]
    (δ : D →+* k) (ρ : D →+* R') (compat : ∀ s, algebraMap k K (δ s) = algebraMap R' K (ρ s))
    (wl : B₀.CoordinateRing →ₐ[k] P)
    (gu : P →+* M ⧸ I.map (algebraMap R' M))
    (constantsA : ∀ z r, algebraMap k K z = algebraMap R' K r →
      gu (algebraMap A₀.CoordinateRing P (algebraMap k A₀.CoordinateRing z)) = Ideal.Quotient.mk _ (algebraMap R' M r))
    (coordsA : ∀ i, gu (algebraMap A₀.CoordinateRing P (![traceFrobX A₀,traceFrobY A₀] i)) = Ideal.Quotient.mk _ (algebraMap W₀.CoordinateRing M (![traceFrobX W₀,traceFrobY W₀] i)))
    (imagesA : ∀ i, gu (wl (![traceFrobX B₀,traceFrobY B₀] i)) = Ideal.Quotient.mk _ (refL (![traceFrobX F,traceFrobY F] i)))
    (fractionA : ∀ (r : U →ₐ[R] U') (A : Fin 2 → M) (x y : F.CoordinateRing)
        (L : F.CoordinateRing →ₐ[R'] M ⧸ I.map (algebraMap R' M))
        (g' : P →+* M ⧸ I.map (algebraMap R' M)),
      (∀ z, g' (algebraMap A₀.CoordinateRing P (algebraMap k A₀.CoordinateRing (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R' M (ρ z))) →
      (∀ i, g' (algebraMap A₀.CoordinateRing P (![traceFrobX A₀,traceFrobY A₀] i)) = Ideal.Quotient.mk _ (A i)) →
      (∀ i, g' (wl (![traceFrobX B₀,traceFrobY B₀] i)) = ![L x,L y] i) →
      transportResidueFraction23 I power
        (r.toRingHom ∘ algebraMap E.CoordinateRing U ∘ ![traceFrobX E,traceFrobY E])
        (r.toRingHom ∘ (f ∘ ![traceFrobX W,traceFrobY W])) A x y L)
    (wr : (pdInfinityRing B₀) →ₐ[k] Q)
    (gv : Q →+* N ⧸ I.map (algebraMap R' N))
    (constantsB : ∀ z r, algebraMap k K z = algebraMap R' K r →
      gv (algebraMap (pdInfinityRing A₀) Q (algebraMap k (pdInfinityRing A₀) z)) = Ideal.Quotient.mk _ (algebraMap R' N r))
    (coordsB : ∀ i, gv (algebraMap (pdInfinityRing A₀) Q (![traceFrobT A₀,traceFrobZ A₀] i)) = Ideal.Quotient.mk _ (algebraMap (pdInfinityRing W₀) N (![traceFrobT W₀,traceFrobZ W₀] i)))
    (imagesB : ∀ i, gv (wr (![traceFrobT B₀,traceFrobZ B₀] i)) = Ideal.Quotient.mk _ (refJ (![traceFrobT F,traceFrobZ F] i)))
    (fractionB : ∀ (r : V →ₐ[R] V') (A : Fin 2 → N) (x y : (pdInfinityRing F))
        (L : (pdInfinityRing F) →ₐ[R'] N ⧸ I.map (algebraMap R' N))
        (g' : Q →+* N ⧸ I.map (algebraMap R' N)),
      (∀ z, g' (algebraMap (pdInfinityRing A₀) Q (algebraMap k (pdInfinityRing A₀) (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R' N (ρ z))) →
      (∀ i, g' (algebraMap (pdInfinityRing A₀) Q (![traceFrobT A₀,traceFrobZ A₀] i)) = Ideal.Quotient.mk _ (A i)) →
      (∀ i, g' (wr (![traceFrobT B₀,traceFrobZ B₀] i)) = ![L x,L y] i) →
      transportResidueFraction23 I power
        (r.toRingHom ∘ algebraMap (pdInfinityRing E) V ∘ ![traceFrobT E,traceFrobZ E])
        (r.toRingHom ∘ (g ∘ ![traceFrobT W,traceFrobZ W])) A x y L)
    : torsorArm23 aW bW cW dW
      ((Ideal.Quotient.mkₐ R' (I.map (algebraMap R' M))).comp refL)
      ((Ideal.Quotient.mkₐ R' (I.map (algebraMap R' N))).comp refJ) power u v (W.map (algebraMap R R')) (E.map (algebraMap R R')) ((transportLiftMatrix (traceTransportBasis W).equiv (traceTransportBasis E).equiv
        (transportDoublePull R (WeierstrassCurve.Affine.CoordinateRing E) (pdInfinityRing E) (pdAffineIntersection E) V S U H a b c d hab hcd f g h hf hg)).map (algebraMap R R')) := by
  obtain ⟨p,q,t,hp,hq,sl,sm,sn,f',g',h',hf',hg',sf,sg,sh⟩ :=
    transport_torsor_base_map24 (JA:=S') (SA₀:=S) (X:=U') (Y:=V') (Z:=H')
      (UA₀:=U) (VA₀:=V) (HA₀:=H) E a' b' c' d' a b c d hb hc hd W f g h hf hg
  obtain ⟨iA,oA⟩ := torsorReadVectors24 (algebraMap E.CoordinateRing U) p.toRingHom
    (traceCurveExtension E R').affine (algebraMap (E.map (algebraMap R R')).CoordinateRing U')
    f (f' ∘ (traceCurveExtension W R').affine) sl sf
    (traceFrobX E) (traceFrobY E) (traceFrobX W) (traceFrobY W)
  obtain ⟨iB,oB⟩ := torsorReadVectors24 (algebraMap (pdInfinityRing E) V) q.toRingHom
    (traceCurveExtension E R').infinity (algebraMap (pdInfinityRing (E.map (algebraMap R R'))) V')
    g (g' ∘ (traceCurveExtension W R').infinity) sm sg
    (traceFrobT E) (traceFrobZ E) (traceFrobT W) (traceFrobZ W)
  rw [(traceCurveExtension E R').x,(traceCurveExtension E R').y] at iA
  rw [(traceCurveExtension E R').t,(traceCurveExtension E R').z] at iB
  simp only [Function.comp_apply,(traceCurveExtension W R').x,(traceCurveExtension W R').y] at oA
  simp only [Function.comp_apply,(traceCurveExtension W R').t,(traceCurveExtension W R').z] at oB
  exact torsorArmRead24 (S:=S) (S':=S') (I:=I) (F:=F) (W₀:=W₀)
    aW bW cW dW refL refJ power u v E W a b c d a' b' c' d' hab hcd hab' hcd'
    f g h hf hg f' g' h' hf' hg' p q t hp hq sf sg sh sl sm sn
    haA haW hbA hbW hcA hcW hdA hdW _ _ _ _ iA oA iB oB
    A₀ B₀ δ ρ compat wl gu constantsA coordsA imagesA (fractionA p)
    wr gv constantsB coordsB imagesB (fractionB q)
#print axioms torsorArmBase24
end Q484.CrystalFull
