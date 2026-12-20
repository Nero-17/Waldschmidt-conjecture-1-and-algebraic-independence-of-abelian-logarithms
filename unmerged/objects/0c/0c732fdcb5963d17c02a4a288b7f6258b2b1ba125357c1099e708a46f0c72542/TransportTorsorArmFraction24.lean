import Q484.CrystalFull.TransportTorsorAffineIntegral23
import Q484.CrystalFull.TransportTorsorInfinity23
import Q484.CrystalFull.TransportTorsorArmCurve23
namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial Filter
universe u
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
variable {O k U W : Type u} [CommRing O] [Field k] [Algebra O k] [CommRing U] [CommRing W]

variable {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K] {p r d : ℕ}
    {S : Type u} [CommRing S] [Finite k]

variable {T B V : Type u} [CommRing T] [CommRing B] [CommRing V]
theorem torsorFractionBoth24
    (hp : p.Prime) (hq : 1 < p^r)
    (α : O →+* traceTransportBall K)
    (β : S →+* traceTransportBall K) (δ : S →+* k) (sur : Function.Surjective δ)
    (hρ : ∀ x y, algebraMap O k x = δ y → ‖(α x : K) - (β y : K)‖ < 1)
    (ker : RingHom.ker δ = Ideal.span {(p:S)}) (card : Nat.card k = p^d) (dvd : d ∣ r)
    (X₀ : WeierstrassCurve.Affine O)
    (Y₀ : WeierstrassCurve.Affine k) (eq : Y₀ = X₀.map (algebraMap O k))
    (hO : Function.Surjective (algebraMap O k))
    [Algebra X₀.CoordinateRing U] [Algebra Y₀.CoordinateRing W] [Algebra O U] [IsScalarTower O X₀.CoordinateRing U]
    (d₀ : X₀.CoordinateRing) (e : Y₀.CoordinateRing)
    [IsLocalization.Away d₀ U] [IsLocalization.Away e W]
    (hd : HEq ((traceCurveExtension X₀ k).affine d₀) e)
    (g : U →+* W)
    (hg : ∀ z, g (algebraMap X₀.CoordinateRing U z) =
      algebraMap Y₀.CoordinateRing W (eq.symm ▸ (traceCurveExtension X₀ k).affine z))
    (t : Fin 2 → U) (w : Fin 2 → W) (ht : ∀ i, g (t i) = w i)
    (D : MvPolynomial (Fin 2) O) (E : MvPolynomial (Fin 2) k)
    (hD : map (algebraMap O k) D = E)
    [Algebra (pdInfinityRing X₀) T] [Algebra (pdInfinityRing Y₀) B] [Algebra (pdInfinityRing (X₀.map (algebraMap O k))) V]
    [IsLocalization.Away ((eval₂Hom (algebraMap O (pdInfinityRing X₀)) ![traceFrobT X₀,traceFrobZ X₀]) D) T]
    [IsLocalization.Away ((eval₂Hom (algebraMap k (pdInfinityRing Y₀)) ![traceFrobT Y₀,traceFrobZ Y₀]) E) B]
    [IsLocalization.Away ((eval₂Hom (algebraMap k (pdInfinityRing (X₀.map (algebraMap O k)))) ![traceFrobT (X₀.map (algebraMap O k)),traceFrobZ (X₀.map (algebraMap O k))]) (map (algebraMap O k) D)) V]
    [Algebra O T] [IsScalarTower O (pdInfinityRing X₀) T]
    :
    ∃ (G : T →+* V) (J : B →+* V),
      (∀ p, G (algebraMap (pdInfinityRing X₀) T ((eval₂Hom (algebraMap O (pdInfinityRing X₀)) ![traceFrobT X₀,traceFrobZ X₀]) p)) = algebraMap (pdInfinityRing (X₀.map (algebraMap O k))) V ((eval₂Hom (algebraMap k (pdInfinityRing (X₀.map (algebraMap O k)))) ![traceFrobT (X₀.map (algebraMap O k)),traceFrobZ (X₀.map (algebraMap O k))]) (map (algebraMap O k) p))) ∧
      (∀ p, J (algebraMap (pdInfinityRing Y₀) B ((eval₂Hom (algebraMap k (pdInfinityRing Y₀)) ![traceFrobT Y₀,traceFrobZ Y₀]) p)) = algebraMap (pdInfinityRing (X₀.map (algebraMap O k))) V ((eval₂Hom (algebraMap k (pdInfinityRing (X₀.map (algebraMap O k)))) ![traceFrobT (X₀.map (algebraMap O k)),traceFrobZ (X₀.map (algebraMap O k))]) (p))) ∧
      ∀ (z₁ : Fin 2 → T) (z₂ : Fin 2 → B), (∀ i, G (z₁ i) = J (z₂ i)) →
    ∀ᶠ m : ℕ in atTop,
      (∀ {R X Y : Type u} [CommRing R] [CommRing X] [CommRing Y]
      [Algebra R X] [Algebra R Y] (π : traceTransportBall K →+* R),
      letI : Algebra O R := (π.comp α).toAlgebra
      let I := Ideal.span {(p:R)}
      ∀ [Algebra O X] [IsScalarTower O R X] (f : U →ₐ[O] X)
        (a : Fin 2 → Y) {Z : Type u} [CommRing Z] [Algebra R Z] (x y : Z) (L : Z →ₐ[R] Y ⧸ (I.map (algebraMap R Y))) (g : W →+* Y ⧸ (I.map (algebraMap R Y))),
      (∀ z, g (algebraMap Y₀.CoordinateRing W (algebraMap k Y₀.CoordinateRing (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R Y (π (β z)))) →
      (∀ i, g (algebraMap Y₀.CoordinateRing W (![traceFrobX Y₀,traceFrobY Y₀] i)) = Ideal.Quotient.mk _ (a i)) →
      (∀ i, g (w i) = ![L x,L y] i) →
      transportResidueFraction23 I (p^(r*m))
        (f.toRingHom ∘ algebraMap X₀.CoordinateRing U ∘ ![traceFrobX X₀,traceFrobY X₀]) (f.toRingHom ∘ t) a x y L) ∧
      (∀ {R X Y : Type u} [CommRing R] [CommRing X] [CommRing Y]
      [Algebra R X] [Algebra R Y] (π : traceTransportBall K →+* R),
      letI : Algebra O R := (π.comp α).toAlgebra
      let I := Ideal.span {(p:R)}
      ∀ [Algebra O X] [IsScalarTower O R X] (f : T →ₐ[O] X)
        (a : Fin 2 → Y) {Z : Type u} [CommRing Z] [Algebra R Z] (x y : Z) (L : Z →ₐ[R] Y ⧸ (I.map (algebraMap R Y))) (G : B →+* Y ⧸ (I.map (algebraMap R Y))),
      (∀ z, G (algebraMap (pdInfinityRing Y₀) B (algebraMap k (pdInfinityRing Y₀) (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R Y (π (β z)))) →
      (∀ i, G (algebraMap (pdInfinityRing Y₀) B (![traceFrobT Y₀,traceFrobZ Y₀] i)) = Ideal.Quotient.mk _ (a i)) →
      (∀ i, G (z₂ i) = ![L x,L y] i) →
      transportResidueFraction23 I (p^(r*m))
        (f.toRingHom ∘ algebraMap (pdInfinityRing X₀) T ∘ ![traceFrobT X₀,traceFrobZ X₀]) (f.toRingHom ∘ z₁) a x y L) := by
  obtain ⟨G,J,hG,hJ,h⟩ := torsorInfinity23 (U:=T) (V:=V) (W:=B)
    X₀ Y₀ eq hO D E hD hp hq α β δ sur hρ ker card dvd
  refine ⟨G,J,hG,hJ,fun z₁ z₂ hz => ?_⟩
  exact (torsorAffineIntegral23 hp hq α β δ sur hρ ker card dvd X₀ Y₀ eq hO d₀ e hd g hg t w ht).and (h z₁ z₂ hz)
#print axioms torsorFractionBoth24
end Q484.CrystalFull

namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial Filter IsLocalRing
universe u
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency true

theorem torsorArmFraction24 {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] {I : Ideal R'}
    {F W₀ : WeierstrassCurve.Affine R'} [F.IsElliptic] [W₀.IsElliptic]
    {M N : Type u} [CommRing M] [CommRing N] [Algebra R' M] [Algebra R' N]
    [Algebra W₀.CoordinateRing M] [Algebra (pdInfinityRing W₀) N]
    (aW bW : pdInfinityRing W₀) (cW dW : W₀.CoordinateRing)
    (L : F.CoordinateRing →ₐ[R'] M ⧸ I.map (algebraMap R' M))
    (J : pdInfinityRing F →ₐ[R'] N ⧸ I.map (algebraMap R' N))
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
    (f' : (WeierstrassCurve.Affine.CoordinateRing (W.map (algebraMap R R'))) →ₐ[R'] U') (g' : (pdInfinityRing (W.map (algebraMap R R'))) →ₐ[R'] V') (h' : (pdAffineIntersection (W.map (algebraMap R R'))) →ₐ[R'] H')
    (hf' : ∀ x, h' (algebraMap (WeierstrassCurve.Affine.CoordinateRing (W.map (algebraMap R R'))) (pdAffineIntersection (W.map (algebraMap R R'))) x) = algebraMap U' H' (f' x))
    (hg' : ∀ y, h' (algebraMap (pdInfinityRing (W.map (algebraMap R R'))) (pdAffineIntersection (W.map (algebraMap R R'))) y) = algebraMap V' H' (g' y))
    (p : U →ₐ[R] U') (q : V →ₐ[R] V') (t : H →ₐ[R] H')
    (hp : ∀ x, t (algebraMap U H x) = algebraMap U' H' (p x))
    (hq : ∀ y, t (algebraMap V H y) = algebraMap V' H' (q y))
    (sf : ∀ x, f' ((traceCurveExtension W R').affine x) = p (f x)) (sg : ∀ y, g' ((traceCurveExtension W R').infinity y) = q (g y))
    (sh : ∀ z, h' ((traceCurveExtension W R').both z) = t (h z))
    (sl : ∀ x, algebraMap (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) U' ((traceCurveExtension E R').affine x) = p (algebraMap (WeierstrassCurve.Affine.CoordinateRing E) U x))
    (sm : ∀ y, algebraMap (pdInfinityRing (E.map (algebraMap R R'))) V' ((traceCurveExtension E R').infinity y) = q (algebraMap (pdInfinityRing E) V y))
    (sn : ∀ z, algebraMap S' H' (algebraMap (pdAffineIntersection (E.map (algebraMap R R'))) S' ((traceCurveExtension E R').both z)) = t (algebraMap S H (algebraMap (pdAffineIntersection E) S z)))
    (haA : eval₂ (algebraMap R' (pdInfinityRing (E.map (algebraMap R R')))) ![traceFrobT (E.map (algebraMap R R')),traceFrobZ (E.map (algebraMap R R'))] (u 0) = a')
    (haW : eval₂ (algebraMap R' (pdInfinityRing W₀)) ![traceFrobT W₀,traceFrobZ W₀] (v 0) = aW)
    (hbA : eval₂ (algebraMap R' (pdInfinityRing (E.map (algebraMap R R')))) ![traceFrobT (E.map (algebraMap R R')),traceFrobZ (E.map (algebraMap R R'))] (u 1) = b')
    (hbW : eval₂ (algebraMap R' (pdInfinityRing W₀)) ![traceFrobT W₀,traceFrobZ W₀] (v 1) = bW)
    (hcA : eval₂ (algebraMap R' (E.map (algebraMap R R')).CoordinateRing) ![traceFrobX (E.map (algebraMap R R')),traceFrobY (E.map (algebraMap R R'))] (u 2) = c')
    (hcW : eval₂ (algebraMap R' W₀.CoordinateRing) ![traceFrobX W₀,traceFrobY W₀] (v 2) = cW)
    (hdA : eval₂ (algebraMap R' (E.map (algebraMap R R')).CoordinateRing) ![traceFrobX (E.map (algebraMap R R')),traceFrobY (E.map (algebraMap R R'))] (u 3) = d')
    (hdW : eval₂ (algebraMap R' W₀.CoordinateRing) ![traceFrobX W₀,traceFrobY W₀] (v 3) = dW)
    (inputA outputA : Fin 2 → U') (inputB outputB : Fin 2 → V')
    (hinputA : inputA = ![algebraMap (E.map (algebraMap R R')).CoordinateRing U' (traceFrobX (E.map (algebraMap R R'))),algebraMap (E.map (algebraMap R R')).CoordinateRing U' (traceFrobY (E.map (algebraMap R R')))])
    (houtputA : outputA = ![f' (traceFrobX (W.map (algebraMap R R'))),f' (traceFrobY (W.map (algebraMap R R')))])
    (hinputB : inputB = ![algebraMap (pdInfinityRing (E.map (algebraMap R R'))) V' (traceFrobT (E.map (algebraMap R R'))),algebraMap (pdInfinityRing (E.map (algebraMap R R'))) V' (traceFrobZ (E.map (algebraMap R R')))])
    (houtputB : outputB = ![g' (traceFrobT (W.map (algebraMap R R'))),g' (traceFrobZ (W.map (algebraMap R R')))])
    (left : transportResidueFraction23 I power
      inputA outputA
      ![algebraMap W₀.CoordinateRing M (traceFrobX W₀),algebraMap W₀.CoordinateRing M (traceFrobY W₀)] (traceFrobX F) (traceFrobY F) L)
    (right : transportResidueFraction23 I power
      inputB outputB
      ![algebraMap (pdInfinityRing W₀) N (traceFrobT W₀),algebraMap (pdInfinityRing W₀) N (traceFrobZ W₀)] (traceFrobT F) (traceFrobZ F) J)
    : torsorArm23 aW bW cW dW L J power u v (W.map (algebraMap R R')) (E.map (algebraMap R R')) ((transportLiftMatrix (traceTransportBasis W).equiv (traceTransportBasis E).equiv
        (transportDoublePull R (WeierstrassCurve.Affine.CoordinateRing E) (pdInfinityRing E) (pdAffineIntersection E) V S U H a b c d hab hcd f g h hf hg)).map (algebraMap R R')) := by
  subst inputA outputA inputB outputB
  exact torsorArmCurve23 (S:=S) (S':=S') (I:=I) (F:=F) (W₀:=W₀)
    aW bW cW dW L J power u v E W a b c d a' b' c' d' hab hcd hab' hcd'
    f g h hf hg f' g' h' hf' hg' p q t hp hq sf sg sh sl sm sn
    haA haW hbA hbW hcA hcW hdA hdW left right
#print axioms torsorArmFraction24
end Q484.CrystalFull
