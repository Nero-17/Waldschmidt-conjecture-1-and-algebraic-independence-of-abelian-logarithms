import Q484.CrystalFull.TransportTorsorArmFrequency25
import Q484.CrystalFull.TransportTorsorArmNatural25
namespace Q484.CrystalFull
open Q484.Crystal Filter
universe u
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency true
theorem torsorArmFrequencyNatural25
    {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K] {p r : ℕ}
    {O S k U V P Q : Type u} [CommRing O] [CommRing S] [Field k]
    [CommRing U] [CommRing V] [CommRing P] [CommRing Q]
    (E : WeierstrassCurve.Affine O) (A₀ : WeierstrassCurve.Affine k)
    [Algebra E.CoordinateRing U] [Algebra (pdInfinityRing E) V]
    [Algebra A₀.CoordinateRing P] [Algebra (pdInfinityRing A₀) Q]
    [Algebra O U] [Algebra O V] [Algebra k P] [Algebra k Q]
    (α : O →+* traceTransportBall K) (β : S →+* traceTransportBall K) (δ : S →+* k)
    (W : WeierstrassCurve.Affine O) (B₀ : WeierstrassCurve.Affine k)
    (f : W.CoordinateRing →ₐ[O] U) (g : pdInfinityRing W →ₐ[O] V)
    (wl : B₀.CoordinateRing →ₐ[k] P) (wr : pdInfinityRing B₀ →ₐ[k] Q)
    (aff :     ∀ᶠ m : ℕ in atTop, ∀ {R X Y : Type u} [CommRing R] [CommRing X] [CommRing Y]
      [Algebra R X] [Algebra R Y] (π : traceTransportBall K →+* R),
      letI : Algebra O R := (π.comp α).toAlgebra
      let I := Ideal.span {(p:R)}
      ∀ [Algebra O X] [IsScalarTower O R X] (φ : U →ₐ[O] X)
        (a : Fin 2 → Y) {Z : Type u} [CommRing Z] [Algebra R Z] (x y : Z) (L : Z →ₐ[R] Y ⧸ (I.map (algebraMap R Y))) (ψ : P →+* Y ⧸ (I.map (algebraMap R Y))),
      (∀ z, ψ (algebraMap A₀.CoordinateRing P (algebraMap k A₀.CoordinateRing (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R Y (π (β z)))) →
      (∀ i, ψ (algebraMap A₀.CoordinateRing P (![traceFrobX A₀,traceFrobY A₀] i)) = Ideal.Quotient.mk _ (a i)) →
      (∀ i, ψ (wl (![traceFrobX B₀,traceFrobY B₀] i)) = ![L x,L y] i) →
      transportResidueFraction23 I (p^(r*m))
        (φ.toRingHom ∘ algebraMap E.CoordinateRing U ∘ ![traceFrobX E,traceFrobY E]) (φ.toRingHom ∘ (f ∘ ![traceFrobX W,traceFrobY W])) a x y L)
    (inf :     ∀ᶠ m : ℕ in atTop, ∀ {R X Y : Type u} [CommRing R] [CommRing X] [CommRing Y]
      [Algebra R X] [Algebra R Y] (π : traceTransportBall K →+* R),
      letI : Algebra O R := (π.comp α).toAlgebra
      let I := Ideal.span {(p:R)}
      ∀ [Algebra O X] [IsScalarTower O R X] (φ : V →ₐ[O] X)
        (a : Fin 2 → Y) {Z : Type u} [CommRing Z] [Algebra R Z] (x y : Z) (L : Z →ₐ[R] Y ⧸ (I.map (algebraMap R Y))) (ψ : Q →+* Y ⧸ (I.map (algebraMap R Y))),
      (∀ z, ψ (algebraMap (pdInfinityRing A₀) Q (algebraMap k (pdInfinityRing A₀) (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R Y (π (β z)))) →
      (∀ i, ψ (algebraMap (pdInfinityRing A₀) Q (![traceFrobT A₀,traceFrobZ A₀] i)) = Ideal.Quotient.mk _ (a i)) →
      (∀ i, ψ (wr (![traceFrobT B₀,traceFrobZ B₀] i)) = ![L x,L y] i) →
      transportResidueFraction23 I (p^(r*m))
        (φ.toRingHom ∘ algebraMap (pdInfinityRing E) V ∘ ![traceFrobT E,traceFrobZ E]) (φ.toRingHom ∘ (g ∘ ![traceFrobT W,traceFrobZ W])) a x y L) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
      let J := (Ideal.span {(p : traceTransportBall K)})^(n+1)
      let R := traceTransportBall K ⧸ J
      let π := Ideal.Quotient.mk J
      letI : Algebra O R := (π.comp α).toAlgebra
      let I := Ideal.span {(p:R)}
      ∀ (F : WeierstrassCurve.Affine R) {U' V' : Type u} [CommRing U'] [CommRing V']
        [Algebra R U'] [Algebra R V'] [Algebra O U'] [Algebra O V']
        [IsScalarTower O R U'] [IsScalarTower O R V'],
    (∀ {M : Type u} [CommRing M] [Algebra R M] (ψ₀ : U →ₐ[O] U') (A : Fin 2 → M) (x y : F.CoordinateRing)
        (L : F.CoordinateRing →ₐ[R] M ⧸ I.map (algebraMap R M))
        (g' : P →+* M ⧸ I.map (algebraMap R M)),
      (∀ z, g' (algebraMap A₀.CoordinateRing P (algebraMap k A₀.CoordinateRing (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R M (π (β z)))) →
      (∀ i, g' (algebraMap A₀.CoordinateRing P (![traceFrobX A₀,traceFrobY A₀] i)) = Ideal.Quotient.mk _ (A i)) →
      (∀ i, g' (wl (![traceFrobX B₀,traceFrobY B₀] i)) = ![L x,L y] i) →
      transportResidueFraction23 I (p^(r*m))
        (ψ₀.toRingHom ∘ algebraMap E.CoordinateRing U ∘ ![traceFrobX E,traceFrobY E])
        (ψ₀.toRingHom ∘ (f ∘ ![traceFrobX W,traceFrobY W])) A x y L)
    ∧ (∀ {N : Type u} [CommRing N] [Algebra R N] (ψ₀ : V →ₐ[O] V') (A : Fin 2 → N) (x y : (pdInfinityRing F))
        (L : (pdInfinityRing F) →ₐ[R] N ⧸ I.map (algebraMap R N))
        (g' : Q →+* N ⧸ I.map (algebraMap R N)),
      (∀ z, g' (algebraMap (pdInfinityRing A₀) Q (algebraMap k (pdInfinityRing A₀) (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R N (π (β z)))) →
      (∀ i, g' (algebraMap (pdInfinityRing A₀) Q (![traceFrobT A₀,traceFrobZ A₀] i)) = Ideal.Quotient.mk _ (A i)) →
      (∀ i, g' (wr (![traceFrobT B₀,traceFrobZ B₀] i)) = ![L x,L y] i) →
      transportResidueFraction23 I (p^(r*m))
        (ψ₀.toRingHom ∘ algebraMap (pdInfinityRing E) V ∘ ![traceFrobT E,traceFrobZ E])
        (ψ₀.toRingHom ∘ (g ∘ ![traceFrobT W,traceFrobZ W])) A x y L) := by
  have h := torsorArmFrequency25 (p:=p) (r:=r) E A₀ α β δ
    (f ∘ ![traceFrobX W, traceFrobY W]) (g ∘ ![traceFrobT W, traceFrobZ W])
    (wl ∘ ![traceFrobX B₀, traceFrobY B₀]) (wr ∘ ![traceFrobT B₀, traceFrobZ B₀]) aff inf
  filter_upwards [h] with m hm
  intro n
  let J := (Ideal.span {(p : traceTransportBall K)})^(n+1)
  letI : Algebra O (traceTransportBall K ⧸ J) := ((Ideal.Quotient.mk J).comp α).toAlgebra
  try dsimp only
  intro F U' V' _ _ _ _ _ _ _ _
  constructor
  · intro M _ _ φ A x y L γ
    exact (hm n).1 φ A x y L γ
  · intro N _ _ φ A x y L γ
    exact (hm n).2 φ A x y L γ
#print axioms torsorArmFrequencyNatural25
end Q484.CrystalFull
