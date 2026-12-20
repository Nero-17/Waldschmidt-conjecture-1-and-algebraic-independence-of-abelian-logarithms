import Q484.CrystalFull.TransportFractionModIntegral
import Q484.CrystalFull.TransportTorsorFractionRead23
namespace Q484.CrystalFull
open Q484.Crystal
open MvPolynomial Filter
universe u
variable {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K] {p r d : ℕ}
variable {O S B A U W k : Type u} [CommRing O] [CommRing S] [CommRing B] [CommRing A]
  [CommRing U] [CommRing W] [Field k] [Finite k]
  [Algebra O B] [Algebra k A] [Algebra B U] [Algebra A W]
set_option maxHeartbeats 3000000
theorem torsorIntegral23
    [Algebra O U] [IsScalarTower O B U] (hp : p.Prime) (hq : 1 < p^r)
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
    ∀ᶠ m : ℕ in atTop, ∀ {R X Y : Type u} [CommRing R] [CommRing X] [CommRing Y]
      [Algebra R X] [Algebra R Y] (π : traceTransportBall K →+* R),
      letI : Algebra O R := (π.comp α).toAlgebra
      let I := Ideal.span {(p:R)}
      ∀ [Algebra O X] [IsScalarTower O R X] (f : U →ₐ[O] X)
        (a : Fin 2 → Y) {Z : Type u} [CommRing Z] [Algebra R Z] (x y : Z) (L : Z →ₐ[R] Y ⧸ (I.map (algebraMap R Y))) (g : W →+* Y ⧸ (I.map (algebraMap R Y))),
      (∀ z, g (algebraMap A W (algebraMap k A (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R Y (π (β z)))) →
      (∀ i, g (algebraMap A W (s' i)) = Ideal.Quotient.mk _ (a i)) →
      (∀ i, g (w i) = ![L x,L y] i) →
      transportResidueFraction23 I (p^(r*m))
        (f.toRingHom ∘ algebraMap B U ∘ s) (f.toRingHom ∘ t) a x y L := by
  filter_upwards [transport_fraction_mod_integral_alg hp hq α ρ β δ sur hρ ker card dvd s s' t w h]
    with m hm R X Y _ _ _ _ _ π
  letI : Algebra O R := (π.comp α).toAlgebra
  intro I _ _ f a Z _ _ x y L g hc hs hw
  apply torsorFractionRead23
  intro b hb
  exact hm π f a b g hc hs (fun i => (hw i).trans (hb i))
#print axioms torsorIntegral23
end Q484.CrystalFull
