import Q484.CrystalFull.TransportFractionModIntegral
namespace Q484.Crystal
open MvPolynomial Filter
universe u
theorem transport_fraction_descend {Y T : Type u} [CommRing Y] [CommRing T]
    (I : Ideal Y) (v : Y →+* T) (sur : Function.Surjective v) (ker : RingHom.ker v ≤ I) :
    ∃ l : T →+* Y ⧸ I, ∀ y, l (v y) = Ideal.Quotient.mk I y := by
  choose r hr using fun x => sur x
  let L := fun x => Ideal.Quotient.mk I (r x)
  have e (y) : L (v y) = Ideal.Quotient.mk I y := by
    apply Ideal.Quotient.eq.mpr
    apply ker
    rw [RingHom.mem_ker,map_sub,hr,sub_self]
  let l : T →+* Y ⧸ I := {
    toFun := L
    map_zero' := by rw [← v.map_zero,e,map_zero]
    map_one' := by rw [← v.map_one,e,map_one]
    map_add' := by
      intro x y
      obtain ⟨a,rfl⟩ := sur x
      obtain ⟨b,rfl⟩ := sur y
      rw [← map_add,e,e,e,map_add]
    map_mul' := by
      intro x y
      obtain ⟨a,rfl⟩ := sur x
      obtain ⟨b,rfl⟩ := sur y
      rw [← map_mul,e,e,e,map_mul] }
  exact ⟨l,e⟩

variable {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K] {p r d : ℕ}
variable {O S B A U W k : Type u} [CommRing O] [CommRing S] [CommRing B] [CommRing A]
  [CommRing U] [CommRing W] [Field k] [Finite k]
  [Algebra O B] [Algebra k A] [Algebra B U] [Algebra A W]
set_option maxHeartbeats 3000000
theorem transport_fraction_thick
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
        (a b : Fin 2 → Y) {T₀ : Type u} [CommRing T₀] (v : Y →+* T₀)
        (g : W →+* T₀), Function.Surjective v → RingHom.ker v ≤ I.map (algebraMap R Y) →
      (∀ z, g (algebraMap A W (algebraMap k A (δ z))) =
        v (algebraMap R Y (π (β z)))) →
      (∀ i, g (algebraMap A W (s' i)) = v (a i)) →
      (∀ i, g (w i) = v (b i)) →
      TransportChartFractions' I (p^(r*m))
        (f.toRingHom ∘ algebraMap B U ∘ s) (f.toRingHom ∘ t) a b := by
  filter_upwards [transport_fraction_mod_integral_alg hp hq α ρ β δ sur hρ ker card dvd s s' t w h]
    with m hm R X Y _ _ _ _ _ π
  letI : Algebra O R := (π.comp α).toAlgebra
  intro I _ _ f a b T₀ _ v g hv hker hc hs hw
  obtain ⟨l,hl⟩ := transport_fraction_descend _ v hv hker
  refine hm π f a b (l.comp g) ?_ ?_ ?_
  · intro z; rw [RingHom.comp_apply,hc,hl]
  · intro i; rw [RingHom.comp_apply,hs,hl]
  · intro i; rw [RingHom.comp_apply,hw,hl]

#print axioms transport_fraction_thick
end Q484.Crystal
