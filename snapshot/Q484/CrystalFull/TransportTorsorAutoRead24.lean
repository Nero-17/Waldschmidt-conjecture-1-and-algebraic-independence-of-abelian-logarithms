import Q484.CrystalFull.TransportTorsorReadFraction24
import Q484.CrystalFull.TransportTorsorAutoLevel24
namespace Q484.CrystalFull
open Q484.Crystal
universe u
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

theorem torsorAutoReadAffine24
    {R X Y B k K S : Type u} [CommRing R] [CommRing X] [CommRing Y]
    [CommRing B] [CommRing k] [CommRing K] [CommRing S]
    [Algebra k B] [Algebra R X] [Algebra R Y] [Algebra k K] [Algebra R K]
    {I : Ideal R} {q : ℕ} {input output : Fin 2 → X}
    (W T : WeierstrassCurve.Affine R) (E F : WeierstrassCurve.Affine k)
    [Algebra E.CoordinateRing B] [Algebra W.CoordinateRing Y]
    (δ : S →+* k) (ρ : S →+* R) (compat : ∀ s, algebraMap k K (δ s) = algebraMap R K (ρ s))
    (wl : F.CoordinateRing →ₐ[k] B) (f : T.CoordinateRing →ₐ[R] Y)
    (g : B →+* Y ⧸ I.map (algebraMap R Y))
    (constants : ∀ z r, algebraMap k K z = algebraMap R K r →
      g (algebraMap E.CoordinateRing B (algebraMap k E.CoordinateRing z)) = Ideal.Quotient.mk _ (algebraMap R Y r))
    (coords : ∀ i, g (algebraMap E.CoordinateRing B (![traceFrobX E,traceFrobY E] i)) = Ideal.Quotient.mk _ (algebraMap W.CoordinateRing Y (![traceFrobX W,traceFrobY W] i)))
    (images : ∀ i, g (wl (![traceFrobX F,traceFrobY F] i)) = Ideal.Quotient.mk _ (f (![traceFrobX T,traceFrobY T] i)))
    (fraction : ∀ (A : Fin 2 → Y) (x y : T.CoordinateRing)
        (L : T.CoordinateRing →ₐ[R] Y ⧸ I.map (algebraMap R Y))
        (g' : B →+* Y ⧸ I.map (algebraMap R Y)),
      (∀ z, g' (algebraMap E.CoordinateRing B (algebraMap k E.CoordinateRing (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R Y (ρ z))) →
      (∀ i, g' (algebraMap E.CoordinateRing B (![traceFrobX E,traceFrobY E] i)) = Ideal.Quotient.mk _ (A i)) →
      (∀ i, g' (wl (![traceFrobX F,traceFrobY F] i)) = ![L x,L y] i) →
      transportResidueFraction23 I q input output A x y L) :
    transportResidueFraction23 I q input output
      ![algebraMap W.CoordinateRing Y (traceFrobX W),algebraMap W.CoordinateRing Y (traceFrobY W)]
      (traceFrobX T) (traceFrobY T) ((Ideal.Quotient.mkₐ R (I.map (algebraMap R Y))).comp f) := by
  refine torsorReadFraction24 (I:=I) δ ρ compat (traceFrobX E) (traceFrobY E)
    (fun i => wl (![traceFrobX F,traceFrobY F] i)) _ _ _ _ _ g constants ?_ images fraction
  intro i
  fin_cases i
  · exact coords 0
  · exact coords 1
#print axioms torsorAutoReadAffine24

theorem torsorAutoReadInfinity24
    {R X Y B k K S : Type u} [CommRing R] [CommRing X] [CommRing Y]
    [CommRing B] [CommRing k] [CommRing K] [CommRing S]
    [Algebra k B] [Algebra R X] [Algebra R Y] [Algebra k K] [Algebra R K]
    {I : Ideal R} {q : ℕ} {input output : Fin 2 → X}
    (W T : WeierstrassCurve.Affine R) (E F : WeierstrassCurve.Affine k)
    [Algebra (pdInfinityRing E) B] [Algebra (pdInfinityRing W) Y]
    (δ : S →+* k) (ρ : S →+* R) (compat : ∀ s, algebraMap k K (δ s) = algebraMap R K (ρ s))
    (wr : (pdInfinityRing F) →ₐ[k] B) (f : (pdInfinityRing T) →ₐ[R] Y)
    (g : B →+* Y ⧸ I.map (algebraMap R Y))
    (constants : ∀ z r, algebraMap k K z = algebraMap R K r →
      g (algebraMap (pdInfinityRing E) B (algebraMap k (pdInfinityRing E) z)) = Ideal.Quotient.mk _ (algebraMap R Y r))
    (coords : ∀ i, g (algebraMap (pdInfinityRing E) B (![traceFrobT E,traceFrobZ E] i)) = Ideal.Quotient.mk _ (algebraMap (pdInfinityRing W) Y (![traceFrobT W,traceFrobZ W] i)))
    (images : ∀ i, g (wr (![traceFrobT F,traceFrobZ F] i)) = Ideal.Quotient.mk _ (f (![traceFrobT T,traceFrobZ T] i)))
    (fraction : ∀ (A : Fin 2 → Y) (x y : (pdInfinityRing T))
        (L : (pdInfinityRing T) →ₐ[R] Y ⧸ I.map (algebraMap R Y))
        (g' : B →+* Y ⧸ I.map (algebraMap R Y)),
      (∀ z, g' (algebraMap (pdInfinityRing E) B (algebraMap k (pdInfinityRing E) (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R Y (ρ z))) →
      (∀ i, g' (algebraMap (pdInfinityRing E) B (![traceFrobT E,traceFrobZ E] i)) = Ideal.Quotient.mk _ (A i)) →
      (∀ i, g' (wr (![traceFrobT F,traceFrobZ F] i)) = ![L x,L y] i) →
      transportResidueFraction23 I q input output A x y L) :
    transportResidueFraction23 I q input output
      ![algebraMap (pdInfinityRing W) Y (traceFrobT W),algebraMap (pdInfinityRing W) Y (traceFrobZ W)]
      (traceFrobT T) (traceFrobZ T) ((Ideal.Quotient.mkₐ R (I.map (algebraMap R Y))).comp f) := by
  refine torsorReadFraction24 (I:=I) δ ρ compat (traceFrobT E) (traceFrobZ E)
    (fun i => wr (![traceFrobT F,traceFrobZ F] i)) _ _ _ _ _ g constants ?_ images fraction
  intro i
  fin_cases i
  · exact coords 0
  · exact coords 1
#print axioms torsorAutoReadInfinity24
end Q484.CrystalFull
