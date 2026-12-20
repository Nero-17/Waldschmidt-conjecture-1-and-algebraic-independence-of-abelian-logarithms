import Q484.CrystalFull.TransportTorsorIntegral23
namespace Q484.Crystal
open MvPolynomial Filter
universe u
variable {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K] {p r d : ℕ}
variable {O S B A U W k : Type u} [CommRing O] [CommRing S] [CommRing B] [CommRing A]
  [CommRing U] [CommRing W] [Field k] [Finite k]
  [Algebra O B] [Algebra k A] [Algebra B U] [Algebra A W]
set_option maxHeartbeats 3000000
theorem transport_fraction_mod_integral_wide24
    [Algebra O U] [IsScalarTower O B U] (hp : p.Prime) (hq : 1 < p^r)
    (α : O →+* traceTransportBall K) {κ : Type u} [Field κ] (ρ : O →+* κ) (ε : k →+* κ)
    (β : S →+* traceTransportBall K) (δ : S →+* k) (sur : Function.Surjective δ)
    (hρ : ∀ x y, ρ x = ε (δ y) → ‖(α x : K) - (β y : K)‖ < 1)
    (ker : RingHom.ker δ = Ideal.span {(p:S)}) (card : Nat.card k = p^d) (dvd : d ∣ r)
    (s : Fin 2 → B) (s' : Fin 2 → A) (t : Fin 2 → U) (w : Fin 2 → W)
    (h : ∃ (P D : Fin 2 → MvPolynomial (Fin 2) O)
      (T E : Fin 2 → MvPolynomial (Fin 2) k),
      (∀ i, map ρ (P i) = map ε (T i)) ∧ (∀ i, map ρ (D i) = map ε (E i)) ∧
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
        (a b : Fin 2 → Y) (g : W →+* Y ⧸ (I.map (algebraMap R Y))),
      (∀ z, g (algebraMap A W (algebraMap k A (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R Y (π (β z)))) →
      (∀ i, g (algebraMap A W (s' i)) = Ideal.Quotient.mk _ (a i)) →
      (∀ i, g (w i) = Ideal.Quotient.mk _ (b i)) →
      TransportChartFractions' I (p^(r*m))
        (f.toRingHom ∘ algebraMap B U ∘ s) (f.toRingHom ∘ t) a b := by
  obtain ⟨P,D,T,E,hP,hD,ht,hw,hu⟩ := h
  choose T' hT using fun i => MvPolynomial.map_surjective δ sur (T i)
  choose E' hE using fun i => MvPolynomial.map_surjective δ sur (E i)
  have close (x : MvPolynomial (Fin 2) O) (y : MvPolynomial (Fin 2) S)
      (he : map ρ x = map ε (map δ y)) (j) :
      ‖((map α x).coeff j : K) - ((map β y).coeff j : K)‖ < 1 := by
    rw [coeff_map,coeff_map]
    apply hρ
    rw [← coeff_map,he,coeff_map,coeff_map]
  filter_upwards [transport_fraction_all_mod hp hq (fun i => map α (P i))
    (fun i => map α (D i)) (fun i => map β (T' i)) (fun i => map β (E' i))
    (fun i => close _ _ ((hP i).trans (congrArg (MvPolynomial.map (σ := Fin 2) ε) (hT i).symm)))
    (fun i => close _ _ ((hD i).trans (congrArg (MvPolynomial.map (σ := Fin 2) ε) (hE i).symm)))
    (fun i => transport_fixed_polynomial δ ker card dvd β (T' i))
    (fun i => transport_fixed_polynomial δ ker card dvd β (E' i))]
    with m hm R X Y _ _ _ _ _ π
  letI : Algebra O R := (π.comp α).toAlgebra
  let I := Ideal.span {(p:R)}
  intro I₀ _ _ f a b g hc hs hw'
  obtain ⟨e,u⟩ := transport_fraction_push s t P D ht (π.comp α) f.toRingHom (by
    intro z
    rw [← IsScalarTower.algebraMap_apply O B U]
    exact (f.commutes z).trans (IsScalarTower.algebraMap_apply O R X z))
  have e' := transport_fraction_mod_push δ (π.comp β) s' w a b I g hc hs hw' T' E'
    (fun i => by rw [hE,hT]; exact hw i)
  refine hm π (f.toRingHom ∘ algebraMap B U ∘ s) (f.toRingHom ∘ t) a b ?_ ?_ ?_
  · intro i; rw [eval₂_map,eval₂_map]; exact e i
  · intro i; rw [eval₂_map,eval₂_map]; exact e' i
  · intro i; rw [eval₂_map]; exact u hu i
#print axioms transport_fraction_mod_integral_wide24
end Q484.Crystal

namespace Q484.CrystalFull
open Q484.Crystal
open MvPolynomial Filter
universe u
variable {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K] {p r d : ℕ}
variable {O S B A U W k : Type u} [CommRing O] [CommRing S] [CommRing B] [CommRing A]
  [CommRing U] [CommRing W] [Field k] [Finite k]
  [Algebra O B] [Algebra k A] [Algebra B U] [Algebra A W]
set_option maxHeartbeats 3000000
theorem torsorIntegralWide24
    [Algebra O U] [IsScalarTower O B U] (hp : p.Prime) (hq : 1 < p^r)
    (α : O →+* traceTransportBall K) {κ : Type u} [Field κ] (ρ : O →+* κ) (ε : k →+* κ)
    (β : S →+* traceTransportBall K) (δ : S →+* k) (sur : Function.Surjective δ)
    (hρ : ∀ x y, ρ x = ε (δ y) → ‖(α x : K) - (β y : K)‖ < 1)
    (ker : RingHom.ker δ = Ideal.span {(p:S)}) (card : Nat.card k = p^d) (dvd : d ∣ r)
    (s : Fin 2 → B) (s' : Fin 2 → A) (t : Fin 2 → U) (w : Fin 2 → W)
    (h : ∃ (P D : Fin 2 → MvPolynomial (Fin 2) O)
      (T E : Fin 2 → MvPolynomial (Fin 2) k),
      (∀ i, map ρ (P i) = map ε (T i)) ∧ (∀ i, map ρ (D i) = map ε (E i)) ∧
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
  filter_upwards [transport_fraction_mod_integral_wide24 hp hq α ρ ε β δ sur hρ ker card dvd s s' t w h]
    with m hm R X Y _ _ _ _ _ π
  letI : Algebra O R := (π.comp α).toAlgebra
  intro I _ _ f a Z _ _ x y L g hc hs hw
  apply torsorFractionRead23
  intro b hb
  exact hm π f a b g hc hs (fun i => (hw i).trans (hb i))
#print axioms torsorIntegralWide24
end Q484.CrystalFull


