import Q484.CrystalFull.TransportTorsorArmLayer25
import Q484.CrystalFull.TransportTorsorArmsLayer24
namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial Filter IsLocalRing
universe u
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency true

def TorsorArmNatural25 {R' : Type u} [CommRing R'] (I : Ideal R')
    {F W₀ : WeierstrassCurve.Affine R'} [F.IsElliptic] [W₀.IsElliptic]
    (aW bW : pdInfinityRing W₀) (cW dW : W₀.CoordinateRing)
    (power : ℕ) (u v : Fin 4 → MvPolynomial (Fin 2) R')
    {k D P Q : Type u} [CommRing k] [CommRing D] [CommRing P] [CommRing Q]
    [Algebra k P] [Algebra k Q]
    (A₀ B₀ : WeierstrassCurve.Affine k) [Algebra A₀.CoordinateRing P] [Algebra (pdInfinityRing A₀) Q]
    (δ : D →+* k) (ρ : D →+* R')
    (wl : B₀.CoordinateRing →ₐ[k] P)
    (wr : (pdInfinityRing B₀) →ₐ[k] Q)
    (X Y : WeierstrassCurve.Affine R') [X.IsElliptic] [Y.IsElliptic]
    (Z : Matrix (Fin 2) (Fin 2) R') : Prop :=
  ∀ {M N : Type u} [CommRing M] [CommRing N] [Algebra R' M] [Algebra R' N]
    [Algebra W₀.CoordinateRing M] [Algebra (pdInfinityRing W₀) N]
    (refL : F.CoordinateRing →ₐ[R'] M) (refJ : pdInfinityRing F →ₐ[R'] N)
    (gu : P →+* M ⧸ I.map (algebraMap R' M))
    (constantsA : ∀ z,
      gu (algebraMap A₀.CoordinateRing P (algebraMap k A₀.CoordinateRing (δ z))) = Ideal.Quotient.mk _ (algebraMap R' M (ρ z)))
    (coordsA : ∀ i, gu (algebraMap A₀.CoordinateRing P (![traceFrobX A₀,traceFrobY A₀] i)) = Ideal.Quotient.mk _ (algebraMap W₀.CoordinateRing M (![traceFrobX W₀,traceFrobY W₀] i)))
    (imagesA : ∀ i, gu (wl (![traceFrobX B₀,traceFrobY B₀] i)) = Ideal.Quotient.mk _ (refL (![traceFrobX F,traceFrobY F] i)))
    (gv : Q →+* N ⧸ I.map (algebraMap R' N))
    (constantsB : ∀ z,
      gv (algebraMap (pdInfinityRing A₀) Q (algebraMap k (pdInfinityRing A₀) (δ z))) = Ideal.Quotient.mk _ (algebraMap R' N (ρ z)))
    (coordsB : ∀ i, gv (algebraMap (pdInfinityRing A₀) Q (![traceFrobT A₀,traceFrobZ A₀] i)) = Ideal.Quotient.mk _ (algebraMap (pdInfinityRing W₀) N (![traceFrobT W₀,traceFrobZ W₀] i)))
    (imagesB : ∀ i, gv (wr (![traceFrobT B₀,traceFrobZ B₀] i)) = Ideal.Quotient.mk _ (refJ (![traceFrobT F,traceFrobZ F] i))),
    torsorArm23 (I:=I) (W:=F) (W₀:=W₀) aW bW cW dW
      ((Ideal.Quotient.mkₐ R' (I.map (algebraMap R' M))).comp refL)
      ((Ideal.Quotient.mkₐ R' (I.map (algebraMap R' N))).comp refJ) power u v X Y Z

theorem torsorArmNatural25 {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] {I : Ideal R'}
    {F W₀ : WeierstrassCurve.Affine R'} [F.IsElliptic] [W₀.IsElliptic]
    (aW bW : pdInfinityRing W₀) (cW dW : W₀.CoordinateRing)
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
    {k D P Q : Type u} [CommRing k] [CommRing D] [CommRing P] [CommRing Q]
    [Algebra k P] [Algebra k Q]
    (A₀ B₀ : WeierstrassCurve.Affine k) [Algebra A₀.CoordinateRing P] [Algebra (pdInfinityRing A₀) Q]
    (δ : D →+* k) (ρ : D →+* R') (sur : Function.Surjective δ)
    {p n : ℕ} (ker : RingHom.ker δ = Ideal.span {(p:D)})
    (hn : (p:R')^(n+1) = 0) (hI : I = Ideal.span {(p:R')})
    (wl : B₀.CoordinateRing →ₐ[k] P)
    (wr : (pdInfinityRing B₀) →ₐ[k] Q)
    (fractionA : ∀ {M : Type u} [CommRing M] [Algebra R' M] (r : U →ₐ[R] U') (A : Fin 2 → M) (x y : F.CoordinateRing)
        (L : F.CoordinateRing →ₐ[R'] M ⧸ I.map (algebraMap R' M))
        (g' : P →+* M ⧸ I.map (algebraMap R' M)),
      (∀ z, g' (algebraMap A₀.CoordinateRing P (algebraMap k A₀.CoordinateRing (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R' M (ρ z))) →
      (∀ i, g' (algebraMap A₀.CoordinateRing P (![traceFrobX A₀,traceFrobY A₀] i)) = Ideal.Quotient.mk _ (A i)) →
      (∀ i, g' (wl (![traceFrobX B₀,traceFrobY B₀] i)) = ![L x,L y] i) →
      transportResidueFraction23 I power
        (r.toRingHom ∘ algebraMap E.CoordinateRing U ∘ ![traceFrobX E,traceFrobY E])
        (r.toRingHom ∘ (f ∘ ![traceFrobX W,traceFrobY W])) A x y L)
    (fractionB : ∀ {N : Type u} [CommRing N] [Algebra R' N] (r : V →ₐ[R] V') (A : Fin 2 → N) (x y : (pdInfinityRing F))
        (L : (pdInfinityRing F) →ₐ[R'] N ⧸ I.map (algebraMap R' N))
        (g' : Q →+* N ⧸ I.map (algebraMap R' N)),
      (∀ z, g' (algebraMap (pdInfinityRing A₀) Q (algebraMap k (pdInfinityRing A₀) (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R' N (ρ z))) →
      (∀ i, g' (algebraMap (pdInfinityRing A₀) Q (![traceFrobT A₀,traceFrobZ A₀] i)) = Ideal.Quotient.mk _ (A i)) →
      (∀ i, g' (wr (![traceFrobT B₀,traceFrobZ B₀] i)) = ![L x,L y] i) →
      transportResidueFraction23 I power
        (r.toRingHom ∘ algebraMap (pdInfinityRing E) V ∘ ![traceFrobT E,traceFrobZ E])
        (r.toRingHom ∘ (g ∘ ![traceFrobT W,traceFrobZ W])) A x y L)
    : TorsorArmNatural25 (F:=F) (W₀:=W₀) I aW bW cW dW power u v A₀ B₀ δ ρ wl wr
      (W.map (algebraMap R R')) (E.map (algebraMap R R')) ((transportLiftMatrix (traceTransportBasis W).equiv (traceTransportBasis E).equiv
        (transportDoublePull R (WeierstrassCurve.Affine.CoordinateRing E) (pdInfinityRing E) (pdAffineIntersection E) V S U H a b c d hab hcd f g h hf hg)).map (algebraMap R R')) := by
  intro M N _ _ _ _ _ _ refL refJ gu constantsA coordsA imagesA gv constantsB coordsB imagesB
  exact torsorArmLayer25 (R:=R) (R':=R') (I:=I) (F:=F) (W₀:=W₀)
    (M:=M) (N:=N) (V:=V) (S:=S) (U:=U) (H:=H)
    (V':=V') (S':=S') (U':=U') (H':=H')
    aW bW cW dW refL refJ power u v E W a b c d a' b' c' d'
    hab hcd hab' hcd' f g h hf hg hb hc hd haA haW hbA hbW hcA hcW hdA hdW
    A₀ B₀ δ ρ sur ker hn hI wl gu constantsA coordsA imagesA (fractionA (M:=M))
    wr gv constantsB coordsB imagesB (fractionB (N:=N))

theorem torsorArmsNatural25 {R : Type} [CommRing R] {p n : ℕ} (hp : p.Prime)
    (hn : (p:R)^n = 0) {I : Ideal R} (g : DividedPowers I) (hm : I = Ideal.span {(p:R)})
    {O k : Type} [CommRing O] [CommRing k] [Finite k] [Algebra O R] [Algebra O k]
    {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    (ρ : traceTransportBall K →+* R) (f : O →+* traceTransportBall K)
    (hρ : ∀ z, algebraMap O R z = ρ (f z))
    (hπ : Function.Surjective (algebraMap O k))
    (hk : RingHom.ker (algebraMap O k) = Ideal.span {(p:O)})
    (A : WeierstrassCurve.Affine O) [A.IsElliptic]
    (b : pdInfinityRing A) (e d : A.CoordinateRing) (n₀ : ℕ)
    (ov : ReferenceOpen (A.map (algebraMap O k)) ((traceCurveExtension A k).infinity b)
      ((traceCurveExtension A k).affine e) ((traceCurveExtension A k).affine d) n₀)
   {V₁ JW₁ U₁ S₁ : Type} [CommRing V₁] [CommRing JW₁]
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
    (wv : ∀ x, wh (traceTransportOverlapMap (A.map (algebraMap O k)) x) = algebraMap V₁ S₁ (wr x)) 
    (q : ℕ) (H Z Z' : WeierstrassCurve.Affine R)
    [H.IsElliptic] [Z.IsElliptic] [Z'.IsElliptic]
    (u₁ u₂ v : Fin 4 → MvPolynomial (Fin 2) R)
    (X Y₂ : Matrix (Fin 2) (Fin 2) R)
    (arm1 :
      let W := A.map (algebraMap O R)
      let B := (traceCurveExtension A R).infinity b
      let C := (traceCurveExtension A R).affine e
      let D := (traceCurveExtension A R).affine d
      TorsorArmNatural25 (F:=W) (W₀:=W) I (traceFrobZ W) B (traceFrobY W * C) D q u₁ v
        (A.map (algebraMap O k)) (A.map (algebraMap O k)) (algebraMap O k) (ρ.comp f) wl wr H H X)
    (arm2 :
      let W := A.map (algebraMap O R)
      let B := (traceCurveExtension A R).infinity b
      let C := (traceCurveExtension A R).affine e
      let D := (traceCurveExtension A R).affine d
      TorsorArmNatural25 (F:=W) (W₀:=W) I (traceFrobZ W) B (traceFrobY W * C) D q u₂ v
        (A.map (algebraMap O k)) (A.map (algebraMap O k)) (algebraMap O k) (ρ.comp f) wl wr Z' Z Y₂) :
    torsorArmsAt24 I q (A.map (algebraMap O R)) H Z Z' u₁ u₂ v X Y₂ := by
  refine torsorArmsLayer24 (JW₁:=JW₁) hp hn g hm ρ f hρ hπ hk A b e d n₀ ov wl wr wh wu wv
    q H Z Z' u₁ u₂ v X Y₂ ?_
  intro W B C D U V _ _ _ _ _ _ l t gu gv a₁ a₂ a₃ b₁ b₂ b₃
  exact ⟨arm1 l t gu a₁ a₂ a₃ gv b₁ b₂ b₃, arm2 l t gu a₁ a₂ a₃ gv b₁ b₂ b₃⟩
#print axioms torsorArmNatural25
#print axioms torsorArmsNatural25
end Q484.CrystalFull
