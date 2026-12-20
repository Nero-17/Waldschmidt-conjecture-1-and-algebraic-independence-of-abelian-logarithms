import Q484.CrystalFull.TransportTorsorFractionSplit24
import Q484.CrystalFull.TransportTorsorIntegralWide24
namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial Filter
universe u
variable {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K] {p r d : ℕ}
variable {O S U V W k κ : Type u} [CommRing O] [CommRing S] [CommRing U] [CommRing V]
    [CommRing W] [Field k] [Finite k] [Field κ] [Algebra O κ] [Algebra k κ]
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency true

theorem torsorAffineWide24
    (C₁ : WeierstrassCurve.Affine O) (C₂ : WeierstrassCurve.Affine k)
    (eq : C₂.map (algebraMap k κ) = C₁.map (algebraMap O κ))
    (surO : Function.Surjective (algebraMap O κ))
    (D : MvPolynomial (Fin 2) O) (E : MvPolynomial (Fin 2) k)
    (hD : map (algebraMap O κ) D = map (algebraMap k κ) E)
    [Algebra (WeierstrassCurve.Affine.CoordinateRing C₁) U] [Algebra (WeierstrassCurve.Affine.CoordinateRing C₂) W] [Algebra (WeierstrassCurve.Affine.CoordinateRing (C₁.map (algebraMap O κ))) V]
    [IsLocalization.Away ((eval₂Hom (algebraMap O (WeierstrassCurve.Affine.CoordinateRing C₁)) ![traceFrobX C₁,traceFrobY C₁]) D) U]
    [IsLocalization.Away ((eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing C₂)) ![traceFrobX C₂,traceFrobY C₂]) E) W]
    [IsLocalization.Away ((eval₂Hom (algebraMap κ (WeierstrassCurve.Affine.CoordinateRing (C₁.map (algebraMap O κ)))) ![traceFrobX (C₁.map (algebraMap O κ)),traceFrobY (C₁.map (algebraMap O κ))]) (map (algebraMap O κ) D)) V]
    [Algebra O U] [IsScalarTower O C₁.CoordinateRing U]
    (hp : p.Prime) (hq : 1 < p^r) (α : O →+* traceTransportBall K)
    (β : S →+* traceTransportBall K) (δ : S →+* k) (sur : Function.Surjective δ)
    (hρ : ∀ x y, algebraMap O κ x = algebraMap k κ (δ y) → ‖(α x : K) - (β y : K)‖ < 1)
    (ker : RingHom.ker δ = Ideal.span {(p:S)}) (card : Nat.card k = p^d) (dvd : d ∣ r) :
    ∃ (g : U →+* V) (j : W →+* V),
      (∀ p, g (algebraMap (WeierstrassCurve.Affine.CoordinateRing C₁) U ((eval₂Hom (algebraMap O (WeierstrassCurve.Affine.CoordinateRing C₁)) ![traceFrobX C₁,traceFrobY C₁]) p)) = algebraMap (WeierstrassCurve.Affine.CoordinateRing (C₁.map (algebraMap O κ))) V ((eval₂Hom (algebraMap κ (WeierstrassCurve.Affine.CoordinateRing (C₁.map (algebraMap O κ)))) ![traceFrobX (C₁.map (algebraMap O κ)),traceFrobY (C₁.map (algebraMap O κ))]) (map (algebraMap O κ) p))) ∧
      (∀ p, j (algebraMap (WeierstrassCurve.Affine.CoordinateRing C₂) W ((eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing C₂)) ![traceFrobX C₂,traceFrobY C₂]) p)) = algebraMap (WeierstrassCurve.Affine.CoordinateRing (C₁.map (algebraMap O κ))) V ((eval₂Hom (algebraMap κ (WeierstrassCurve.Affine.CoordinateRing (C₁.map (algebraMap O κ)))) ![traceFrobX (C₁.map (algebraMap O κ)),traceFrobY (C₁.map (algebraMap O κ))]) (map (algebraMap k κ) p))) ∧
      ∀ (t : Fin 2 → U) (w : Fin 2 → W), (∀ i, g (t i) = j (w i)) →
    ∀ᶠ m : ℕ in atTop, ∀ {R X Y : Type u} [CommRing R] [CommRing X] [CommRing Y]
      [Algebra R X] [Algebra R Y] (π : traceTransportBall K →+* R),
      letI : Algebra O R := (π.comp α).toAlgebra
      let I := Ideal.span {(p:R)}
      ∀ [Algebra O X] [IsScalarTower O R X] (f : U →ₐ[O] X)
        (a : Fin 2 → Y) {Z : Type u} [CommRing Z] [Algebra R Z] (x y : Z) (L : Z →ₐ[R] Y ⧸ (I.map (algebraMap R Y))) (g : W →+* Y ⧸ (I.map (algebraMap R Y))),
      (∀ z, g (algebraMap C₂.CoordinateRing W (algebraMap k C₂.CoordinateRing (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R Y (π (β z)))) →
      (∀ i, g (algebraMap C₂.CoordinateRing W (![traceFrobX C₂,traceFrobY C₂] i)) = Ideal.Quotient.mk _ (a i)) →
      (∀ i, g (w i) = ![L x,L y] i) →
      transportResidueFraction23 I (p^(r*m))
        (f.toRingHom ∘ algebraMap C₁.CoordinateRing U ∘ ![traceFrobX C₁,traceFrobY C₁]) (f.toRingHom ∘ t) a x y L := by
  obtain ⟨g,j,hg,hj,h⟩ := transport_fraction_affine_split24 (k:=κ) (U:=U) (V:=V) (W:=W)
    C₁ C₂ eq surO D E hD
  refine ⟨g,j,hg,hj,fun t w hw => ?_⟩
  exact torsorIntegralWide24 hp hq α (algebraMap O κ) (algebraMap k κ) β δ sur hρ ker card dvd
    ![traceFrobX C₁,traceFrobY C₁] ![traceFrobX C₂,traceFrobY C₂] t w (h t w hw)

#print axioms torsorAffineWide24
end Q484.CrystalFull

