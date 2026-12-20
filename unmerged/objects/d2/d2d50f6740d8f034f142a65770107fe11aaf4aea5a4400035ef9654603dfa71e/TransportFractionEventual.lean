import Q484.CrystalFull.TransportFractionPush
import Q484.CrystalFull.TransportLiftSquareFixed
namespace Q484.Crystal
open MvPolynomial Filter
universe u
variable {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K] {p r d : ℕ}
variable {S B A U W k L : Type u} [CommRing S] [CommRing B] [CommRing A]
  [CommRing U] [CommRing W] [CommRing k] [Field L] [Finite L]
  [Algebra (traceTransportBall K) B] [Algebra S A] [Algebra B U] [Algebra A W]
set_option maxHeartbeats 2500000
theorem transport_fraction_eventual (hp : p.Prime) (hq : 1 < p^r)
    (ρ : traceTransportBall K →+* k)
    (hρ : ∀ {P Q : MvPolynomial (Fin 2) (traceTransportBall K)}, map ρ P = map ρ Q →
      ∀ j, ‖(P.coeff j : K) - (Q.coeff j : K)‖ < 1)
    (ι : S →+* traceTransportBall K) (δ : S →+* L)
    (ker : RingHom.ker δ = Ideal.span {(p:S)}) (card : Nat.card L = p^d) (dvd : d ∣ r)
    (s : Fin 2 → B) (s' : Fin 2 → A) (t : Fin 2 → U) (w : Fin 2 → W)
    (h : ∃ (P D : Fin 2 → MvPolynomial (Fin 2) (traceTransportBall K))
      (T E : Fin 2 → MvPolynomial (Fin 2) S),
      (∀ i, map ρ (P i) = map ρ (map ι (T i))) ∧ (∀ i, map ρ (D i) = map ρ (map ι (E i))) ∧
      (∀ i, t i * algebraMap B U (eval₂Hom (algebraMap (traceTransportBall K) B) s (D i)) =
        algebraMap B U (eval₂Hom (algebraMap (traceTransportBall K) B) s (P i))) ∧
      (∀ i, w i * algebraMap A W (eval₂Hom (algebraMap S A) s' (E i)) =
        algebraMap A W (eval₂Hom (algebraMap S A) s' (T i))) ∧
      (∀ i, IsUnit (algebraMap B U (eval₂Hom (algebraMap (traceTransportBall K) B) s (D i))))) :
    ∀ᶠ m : ℕ in atTop, ∀ {R X Y : Type u} [CommRing R] [CommRing X] [CommRing Y]
      [Algebra R X] [Algebra R Y] (π : traceTransportBall K →+* R) (f : U →+* X) (g : W →+* Y),
      (∀ z, f (algebraMap B U (algebraMap (traceTransportBall K) B z)) = algebraMap R X (π z)) →
      (∀ z, g (algebraMap A W (algebraMap S A z)) = algebraMap R Y (π (ι z))) →
      TransportChartFractions (Ideal.span {(p:R)}) (p^(r*m))
        (f ∘ algebraMap B U ∘ s) (f ∘ t) (g ∘ algebraMap A W ∘ s') (g ∘ w) := by
  obtain ⟨P,D,T,E,hP,hD,ht,hw,hu⟩ := h
  filter_upwards [transport_fraction_all hp hq P D (fun i => map ι (T i)) (fun i => map ι (E i))
    (fun i => hρ (hP i)) (fun i => hρ (hD i))
    (fun i => transport_fixed_polynomial δ ker card dvd ι (T i))
    (fun i => transport_fixed_polynomial δ ker card dvd ι (E i))] with m hm R X Y _ _ _ _ _ π f g hf hg
  obtain ⟨e,u⟩ := transport_fraction_push s t P D ht π f hf
  have e' := (transport_fraction_push s' w T E hw (π.comp ι) g hg).1
  refine hm π _ _ _ _ e ?_ (u hu)
  intro i
  rw [eval₂_map,eval₂_map]
  exact e' i
#print axioms transport_fraction_eventual
end Q484.Crystal
