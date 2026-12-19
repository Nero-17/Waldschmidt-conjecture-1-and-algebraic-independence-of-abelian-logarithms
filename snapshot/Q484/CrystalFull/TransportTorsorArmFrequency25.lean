import Q484.CrystalFull.TransportTorsorAffineWide24
import Q484.CrystalFull.TransportTorsorInfinityWide24
namespace Q484.CrystalFull
open Q484.Crystal Filter
universe u
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency true
theorem torsorArmFrequency25
    {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K] {p r : ℕ}
    {O S k U V P Q : Type u} [CommRing O] [CommRing S] [Field k]
    [CommRing U] [CommRing V] [CommRing P] [CommRing Q]
    (E : WeierstrassCurve.Affine O) (A₀ : WeierstrassCurve.Affine k)
    [Algebra E.CoordinateRing U] [Algebra (pdInfinityRing E) V]
    [Algebra A₀.CoordinateRing P] [Algebra (pdInfinityRing A₀) Q]
    [Algebra O U] [Algebra O V]
    (α : O →+* traceTransportBall K) (β : S →+* traceTransportBall K) (δ : S →+* k)
    (ta : Fin 2 → U) (tb : Fin 2 → V) (wa : Fin 2 → P) (wb : Fin 2 → Q)
    (aff :     ∀ᶠ m : ℕ in atTop, ∀ {R X Y : Type u} [CommRing R] [CommRing X] [CommRing Y]
      [Algebra R X] [Algebra R Y] (π : traceTransportBall K →+* R),
      letI : Algebra O R := (π.comp α).toAlgebra
      let I := Ideal.span {(p:R)}
      ∀ [Algebra O X] [IsScalarTower O R X] (f : U →ₐ[O] X)
        (a : Fin 2 → Y) {Z : Type u} [CommRing Z] [Algebra R Z] (x y : Z) (L : Z →ₐ[R] Y ⧸ (I.map (algebraMap R Y))) (g : P →+* Y ⧸ (I.map (algebraMap R Y))),
      (∀ z, g (algebraMap A₀.CoordinateRing P (algebraMap k A₀.CoordinateRing (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R Y (π (β z)))) →
      (∀ i, g (algebraMap A₀.CoordinateRing P (![traceFrobX A₀,traceFrobY A₀] i)) = Ideal.Quotient.mk _ (a i)) →
      (∀ i, g (wa i) = ![L x,L y] i) →
      transportResidueFraction23 I (p^(r*m))
        (f.toRingHom ∘ algebraMap E.CoordinateRing U ∘ ![traceFrobX E,traceFrobY E]) (f.toRingHom ∘ ta) a x y L)
    (inf :     ∀ᶠ m : ℕ in atTop, ∀ {R X Y : Type u} [CommRing R] [CommRing X] [CommRing Y]
      [Algebra R X] [Algebra R Y] (π : traceTransportBall K →+* R),
      letI : Algebra O R := (π.comp α).toAlgebra
      let I := Ideal.span {(p:R)}
      ∀ [Algebra O X] [IsScalarTower O R X] (f : V →ₐ[O] X)
        (a : Fin 2 → Y) {Z : Type u} [CommRing Z] [Algebra R Z] (x y : Z) (L : Z →ₐ[R] Y ⧸ (I.map (algebraMap R Y))) (g : Q →+* Y ⧸ (I.map (algebraMap R Y))),
      (∀ z, g (algebraMap (pdInfinityRing A₀) Q (algebraMap k (pdInfinityRing A₀) (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R Y (π (β z)))) →
      (∀ i, g (algebraMap (pdInfinityRing A₀) Q (![traceFrobT A₀,traceFrobZ A₀] i)) = Ideal.Quotient.mk _ (a i)) →
      (∀ i, g (wb i) = ![L x,L y] i) →
      transportResidueFraction23 I (p^(r*m))
        (f.toRingHom ∘ algebraMap (pdInfinityRing E) V ∘ ![traceFrobT E,traceFrobZ E]) (f.toRingHom ∘ tb) a x y L) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
      let J := (Ideal.span {(p : traceTransportBall K)})^(n+1)
      let R := traceTransportBall K ⧸ J
      let π := Ideal.Quotient.mk J
      letI : Algebra O R := (π.comp α).toAlgebra
      (∀ {X Y : Type u} [CommRing X] [CommRing Y] [Algebra R X] [Algebra R Y],
      let I := Ideal.span {(p:R)}
      ∀ [Algebra O X] [IsScalarTower O R X] (f : U →ₐ[O] X)
        (a : Fin 2 → Y) {Z : Type u} [CommRing Z] [Algebra R Z] (x y : Z) (L : Z →ₐ[R] Y ⧸ (I.map (algebraMap R Y))) (g : P →+* Y ⧸ (I.map (algebraMap R Y))),
      (∀ z, g (algebraMap A₀.CoordinateRing P (algebraMap k A₀.CoordinateRing (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R Y (π (β z)))) →
      (∀ i, g (algebraMap A₀.CoordinateRing P (![traceFrobX A₀,traceFrobY A₀] i)) = Ideal.Quotient.mk _ (a i)) →
      (∀ i, g (wa i) = ![L x,L y] i) →
      transportResidueFraction23 I (p^(r*m))
        (f.toRingHom ∘ algebraMap E.CoordinateRing U ∘ ![traceFrobX E,traceFrobY E]) (f.toRingHom ∘ ta) a x y L) ∧
      (∀ {X Y : Type u} [CommRing X] [CommRing Y] [Algebra R X] [Algebra R Y],
      let I := Ideal.span {(p:R)}
      ∀ [Algebra O X] [IsScalarTower O R X] (f : V →ₐ[O] X)
        (a : Fin 2 → Y) {Z : Type u} [CommRing Z] [Algebra R Z] (x y : Z) (L : Z →ₐ[R] Y ⧸ (I.map (algebraMap R Y))) (g : Q →+* Y ⧸ (I.map (algebraMap R Y))),
      (∀ z, g (algebraMap (pdInfinityRing A₀) Q (algebraMap k (pdInfinityRing A₀) (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R Y (π (β z)))) →
      (∀ i, g (algebraMap (pdInfinityRing A₀) Q (![traceFrobT A₀,traceFrobZ A₀] i)) = Ideal.Quotient.mk _ (a i)) →
      (∀ i, g (wb i) = ![L x,L y] i) →
      transportResidueFraction23 I (p^(r*m))
        (f.toRingHom ∘ algebraMap (pdInfinityRing E) V ∘ ![traceFrobT E,traceFrobZ E]) (f.toRingHom ∘ tb) a x y L) := by
  filter_upwards [aff, inf] with m ha hb
  intro n
  let π := Ideal.Quotient.mk ((Ideal.span {(p : traceTransportBall K)})^(n+1))
  constructor
  · intro X Y _ _ _ _
    exact ha (X:=X) (Y:=Y) π
  · intro X Y _ _ _ _
    exact hb (X:=X) (Y:=Y) π
#print axioms torsorArmFrequency25
end Q484.CrystalFull
