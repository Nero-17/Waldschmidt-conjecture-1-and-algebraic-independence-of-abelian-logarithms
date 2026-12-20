import Q484.CrystalFull.TransportFractionIntegral
namespace Q484.Crystal
open MvPolynomial Filter
universe u
variable {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K] {p r d : ℕ}
variable {O S B A U W k L : Type u} [CommRing O] [CommRing S] [CommRing B] [CommRing A]
  [CommRing U] [CommRing W] [CommRing k] [Field L] [Finite L]
  [Algebra O B] [Algebra S A] [Algebra B U] [Algebra A W]
set_option maxHeartbeats 2500000
theorem transport_fraction_integral_alg
    [Algebra O U] [Algebra S W] [IsScalarTower O B U] [IsScalarTower S A W] (hp : p.Prime) (hq : 1 < p^r)
    (α : O →+* traceTransportBall K) (ρ : O →+* k)
    (hρ : ∀ {P Q : MvPolynomial (Fin 2) O}, map ρ P = map ρ Q →
      ∀ j, ‖((map α P).coeff j : K) - ((map α Q).coeff j : K)‖ < 1)
    (ι : S →+* O) (δ : S →+* L)
    (ker : RingHom.ker δ = Ideal.span {(p:S)}) (card : Nat.card L = p^d) (dvd : d ∣ r)
    (s : Fin 2 → B) (s' : Fin 2 → A) (t : Fin 2 → U) (w : Fin 2 → W)
    (h : ∃ (P D : Fin 2 → MvPolynomial (Fin 2) O)
      (T E : Fin 2 → MvPolynomial (Fin 2) S),
      (∀ i, map ρ (P i) = map ρ (map ι (T i))) ∧ (∀ i, map ρ (D i) = map ρ (map ι (E i))) ∧
      (∀ i, t i * algebraMap B U (eval₂Hom (algebraMap O B) s (D i)) =
        algebraMap B U (eval₂Hom (algebraMap O B) s (P i))) ∧
      (∀ i, w i * algebraMap A W (eval₂Hom (algebraMap S A) s' (E i)) =
        algebraMap A W (eval₂Hom (algebraMap S A) s' (T i))) ∧
      (∀ i, IsUnit (algebraMap B U (eval₂Hom (algebraMap O B) s (D i))))) :
    ∀ᶠ m : ℕ in atTop, ∀ {R X Y : Type u} [CommRing R] [CommRing X] [CommRing Y]
      [Algebra R X] [Algebra R Y] (π : traceTransportBall K →+* R),
      letI : Algebra O R := (π.comp α).toAlgebra
      letI : Algebra S R := ((π.comp α).comp ι).toAlgebra
      ∀ [Algebra O X] [Algebra S Y] [IsScalarTower O R X] [IsScalarTower S R Y]
        (f : U →ₐ[O] X) (g : W →ₐ[S] Y),
      TransportChartFractions (Ideal.span {(p:R)}) (p^(r*m))
        (f.toRingHom ∘ algebraMap B U ∘ s) (f.toRingHom ∘ t)
        (g.toRingHom ∘ algebraMap A W ∘ s') (g.toRingHom ∘ w) := by
  filter_upwards [transport_fraction_integral hp hq α ρ hρ ι δ ker card dvd s s' t w h]
    with m hm R X Y _ _ _ _ _ π
  letI : Algebra O R := (π.comp α).toAlgebra
  letI : Algebra S R := ((π.comp α).comp ι).toAlgebra
  intro _ _ _ _ f g
  refine hm π f.toRingHom g.toRingHom ?_ ?_
  · intro z
    rw [← IsScalarTower.algebraMap_apply O B U]
    exact (f.commutes z).trans (IsScalarTower.algebraMap_apply O R X z)
  · intro z
    rw [← IsScalarTower.algebraMap_apply S A W]
    exact (g.commutes z).trans (IsScalarTower.algebraMap_apply S R Y z)
#print axioms transport_fraction_integral_alg
end Q484.Crystal
