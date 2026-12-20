import Q484.CrystalFull.TransportFractionModPlane
import Q484.CrystalFull.TransportTorsorIntegral23
namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial Filter
universe u
variable {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K] {p r d : ℕ}
variable {O S U V W k : Type u} [CommRing O] [CommRing S] [CommRing U] [CommRing V]
    [CommRing W] [Field k] [Finite k] [Algebra O k]
set_option maxHeartbeats 4500000

theorem torsorInfinity23
    (C₁ : WeierstrassCurve.Affine O) (C₂ : WeierstrassCurve.Affine k)
    (eq : C₂ = C₁.map (algebraMap O k))
    (surO : Function.Surjective (algebraMap O k))
    (D : MvPolynomial (Fin 2) O) (E : MvPolynomial (Fin 2) k)
    (hD : map (algebraMap O k) D = E)
    [Algebra (pdInfinityRing C₁) U] [Algebra (pdInfinityRing C₂) W] [Algebra (pdInfinityRing (C₁.map (algebraMap O k))) V]
    [IsLocalization.Away ((eval₂Hom (algebraMap O (pdInfinityRing C₁)) ![traceFrobT C₁,traceFrobZ C₁]) D) U]
    [IsLocalization.Away ((eval₂Hom (algebraMap k (pdInfinityRing C₂)) ![traceFrobT C₂,traceFrobZ C₂]) E) W]
    [IsLocalization.Away ((eval₂Hom (algebraMap k (pdInfinityRing (C₁.map (algebraMap O k)))) ![traceFrobT (C₁.map (algebraMap O k)),traceFrobZ (C₁.map (algebraMap O k))]) (map (algebraMap O k) D)) V]
    [Algebra O U] [IsScalarTower O (pdInfinityRing C₁) U]
    (hp : p.Prime) (hq : 1 < p^r) (α : O →+* traceTransportBall K)
    (β : S →+* traceTransportBall K) (δ : S →+* k) (sur : Function.Surjective δ)
    (hρ : ∀ x y, algebraMap O k x = δ y → ‖(α x : K) - (β y : K)‖ < 1)
    (ker : RingHom.ker δ = Ideal.span {(p:S)}) (card : Nat.card k = p^d) (dvd : d ∣ r) :
    ∃ (g : U →+* V) (j : W →+* V),
      (∀ p, g (algebraMap (pdInfinityRing C₁) U ((eval₂Hom (algebraMap O (pdInfinityRing C₁)) ![traceFrobT C₁,traceFrobZ C₁]) p)) = algebraMap (pdInfinityRing (C₁.map (algebraMap O k))) V ((eval₂Hom (algebraMap k (pdInfinityRing (C₁.map (algebraMap O k)))) ![traceFrobT (C₁.map (algebraMap O k)),traceFrobZ (C₁.map (algebraMap O k))]) (map (algebraMap O k) p))) ∧
      (∀ p, j (algebraMap (pdInfinityRing C₂) W ((eval₂Hom (algebraMap k (pdInfinityRing C₂)) ![traceFrobT C₂,traceFrobZ C₂]) p)) = algebraMap (pdInfinityRing (C₁.map (algebraMap O k))) V ((eval₂Hom (algebraMap k (pdInfinityRing (C₁.map (algebraMap O k)))) ![traceFrobT (C₁.map (algebraMap O k)),traceFrobZ (C₁.map (algebraMap O k))]) (p))) ∧
      ∀ (t : Fin 2 → U) (w : Fin 2 → W), (∀ i, g (t i) = j (w i)) →
    ∀ᶠ m : ℕ in atTop, ∀ {R X Y : Type u} [CommRing R] [CommRing X] [CommRing Y]
      [Algebra R X] [Algebra R Y] (π : traceTransportBall K →+* R),
      letI : Algebra O R := (π.comp α).toAlgebra
      let I := Ideal.span {(p:R)}
      ∀ [Algebra O X] [IsScalarTower O R X] (f : U →ₐ[O] X)
        (a : Fin 2 → Y) {Z : Type u} [CommRing Z] [Algebra R Z] (x y : Z) (L : Z →ₐ[R] Y ⧸ (I.map (algebraMap R Y))) (g : W →+* Y ⧸ (I.map (algebraMap R Y))),
      (∀ z, g (algebraMap (pdInfinityRing C₂) W (algebraMap k (pdInfinityRing C₂) (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R Y (π (β z)))) →
      (∀ i, g (algebraMap (pdInfinityRing C₂) W (![traceFrobT C₂,traceFrobZ C₂] i)) = Ideal.Quotient.mk _ (a i)) →
      (∀ i, g (w i) = ![L x,L y] i) →
      transportResidueFraction23 I (p^(r*m))
        (f.toRingHom ∘ algebraMap (pdInfinityRing C₁) U ∘ ![traceFrobT C₁,traceFrobZ C₁]) (f.toRingHom ∘ t) a x y L := by
  obtain ⟨g,j,hg,hj,h⟩ := transport_fraction_mod_infinity (U:=U) (V:=V) (W:=W)
    C₁ C₂ eq surO D E hD
  refine ⟨g,j,hg,hj,fun t w hw => ?_⟩
  exact torsorIntegral23 hp hq α (algebraMap O k) β δ sur hρ ker card dvd
    ![traceFrobT C₁,traceFrobZ C₁] ![traceFrobT C₂,traceFrobZ C₂] t w (h t w hw)

#print axioms torsorInfinity23
end Q484.CrystalFull

