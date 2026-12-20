import Q484.CrystalFull.TransportFractionModIntegral
namespace Q484.Crystal
open MvPolynomial Filter
universe u
variable {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K] {p r d : ℕ}
variable {O S B A U W k : Type u} [CommRing O] [CommRing S] [CommRing B] [CommRing A]
  [CommRing U] [CommRing W] [Field k] [Finite k]
  [Algebra O B] [Algebra k A] [Algebra B U] [Algebra A W]
  [Algebra O U] [IsScalarTower O B U]
set_option maxHeartbeats 3000000
def TransportReferenceChart (p r : ℕ) (α : O →+* traceTransportBall K)
    (β : S →+* traceTransportBall K) (δ : S →+* k)
    (s : Fin 2 → B) (s' : Fin 2 → A) (t : Fin 2 → U) (w : Fin 2 → W) : Prop :=
    ∀ {R X Y : Type u} [CommRing R] [CommRing X] [CommRing Y]
      [Algebra R X] [Algebra R Y] (π : traceTransportBall K →+* R),
      letI : Algebra O R := (π.comp α).toAlgebra
      let I := Ideal.span {(p:R)}
      ∀ [Algebra O X] [IsScalarTower O R X] (f : U →ₐ[O] X)
        (a b : Fin 2 → Y) (g : W →+* Y ⧸ (I.map (algebraMap R Y))),
      (∀ z, g (algebraMap A W (algebraMap k A (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R Y (π (β z)))) →
      (∀ i, g (algebraMap A W (s' i)) = Ideal.Quotient.mk _ (a i)) →
      (∀ i, g (w i) = Ideal.Quotient.mk _ (b i)) →
      TransportChartFractions' I (p^r)
        (f.toRingHom ∘ algebraMap B U ∘ s) (f.toRingHom ∘ t) a b

theorem transport_reference_chart
    (hp : p.Prime) (hq : 1 < p^r)
    (α : O →+* traceTransportBall K) (ρ : O →+* k)
    (β : S →+* traceTransportBall K) (δ : S →+* k) (sur : Function.Surjective δ)
    (hρ : ∀ x y, ρ x = δ y → ‖(α x : K) - (β y : K)‖ < 1)
    (ker : RingHom.ker δ = Ideal.span {(p:S)}) (card : Nat.card k = p^d) (dvd : d ∣ r)
    (s : Fin 2 → B) (s' : Fin 2 → A) (t : Fin 2 → U) (w : Fin 2 → W)
    (h : ∃ (P D : Fin 2 → MvPolynomial (Fin 2) O)
      (T E : Fin 2 → MvPolynomial (Fin 2) k),
      (∀ i, map ρ (P i) = T i) ∧ (∀ i, map ρ (D i) = E i) ∧
      (∀ i, t i * algebraMap B U (eval₂Hom (algebraMap O B) s (D i)) =
        algebraMap B U (eval₂Hom (algebraMap O B) s (P i))) ∧
      (∀ i, w i * algebraMap A W (eval₂Hom (algebraMap k A) s' (E i)) =
        algebraMap A W (eval₂Hom (algebraMap k A) s' (T i))) ∧
      (∀ i, IsUnit (algebraMap B U (eval₂Hom (algebraMap O B) s (D i))))) :
    ∀ᶠ m : ℕ in atTop, TransportReferenceChart p (r*m) α β δ s s' t w :=
  transport_fraction_mod_integral_alg hp hq α ρ β δ sur hρ ker card dvd s s' t w h
#print axioms transport_reference_chart
end Q484.Crystal
