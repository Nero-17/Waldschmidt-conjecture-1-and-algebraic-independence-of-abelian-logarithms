import Q484.CrystalFull.TransportTorsorIntegral23
import Q484.CrystalFull.TransportTorsorAffine23
namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial Filter
universe u
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
variable {O k U W : Type u} [CommRing O] [Field k] [Algebra O k] [CommRing U] [CommRing W]

variable {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K] {p r d : ℕ}
    {S : Type u} [CommRing S] [Finite k]
theorem torsorAffineIntegral23
    (hp : p.Prime) (hq : 1 < p^r)
    (α : O →+* traceTransportBall K)
    (β : S →+* traceTransportBall K) (δ : S →+* k) (sur : Function.Surjective δ)
    (hρ : ∀ x y, algebraMap O k x = δ y → ‖(α x : K) - (β y : K)‖ < 1)
    (ker : RingHom.ker δ = Ideal.span {(p:S)}) (card : Nat.card k = p^d) (dvd : d ∣ r)
    (X₀ : WeierstrassCurve.Affine O)
    (Y₀ : WeierstrassCurve.Affine k) (eq : Y₀ = X₀.map (algebraMap O k))
    (hO : Function.Surjective (algebraMap O k))
    [Algebra X₀.CoordinateRing U] [Algebra Y₀.CoordinateRing W] [Algebra O U] [IsScalarTower O X₀.CoordinateRing U]
    (d₀ : X₀.CoordinateRing) (e : Y₀.CoordinateRing)
    [IsLocalization.Away d₀ U] [IsLocalization.Away e W]
    (hd : HEq ((traceCurveExtension X₀ k).affine d₀) e)
    (g : U →+* W)
    (hg : ∀ z, g (algebraMap X₀.CoordinateRing U z) =
      algebraMap Y₀.CoordinateRing W (eq.symm ▸ (traceCurveExtension X₀ k).affine z))
    (t : Fin 2 → U) (w : Fin 2 → W) (ht : ∀ i, g (t i) = w i) :
    ∀ᶠ m : ℕ in atTop, ∀ {R X Y : Type u} [CommRing R] [CommRing X] [CommRing Y]
      [Algebra R X] [Algebra R Y] (π : traceTransportBall K →+* R),
      letI : Algebra O R := (π.comp α).toAlgebra
      let I := Ideal.span {(p:R)}
      ∀ [Algebra O X] [IsScalarTower O R X] (f : U →ₐ[O] X)
        (a : Fin 2 → Y) {Z : Type u} [CommRing Z] [Algebra R Z] (x y : Z) (L : Z →ₐ[R] Y ⧸ (I.map (algebraMap R Y))) (g : W →+* Y ⧸ (I.map (algebraMap R Y))),
      (∀ z, g (algebraMap Y₀.CoordinateRing W (algebraMap k Y₀.CoordinateRing (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R Y (π (β z)))) →
      (∀ i, g (algebraMap Y₀.CoordinateRing W (![traceFrobX Y₀,traceFrobY Y₀] i)) = Ideal.Quotient.mk _ (a i)) →
      (∀ i, g (w i) = ![L x,L y] i) →
      transportResidueFraction23 I (p^(r*m))
        (f.toRingHom ∘ algebraMap X₀.CoordinateRing U ∘ ![traceFrobX X₀,traceFrobY X₀]) (f.toRingHom ∘ t) a x y L := by
  exact torsorIntegral23 hp hq α (algebraMap O k) β δ sur hρ ker card dvd
    ![traceFrobX X₀,traceFrobY X₀] ![traceFrobX Y₀,traceFrobY Y₀] t w
    (torsorAffine23 X₀ Y₀ eq hO d₀ e hd g hg t w ht)
#print axioms torsorAffineIntegral23
end Q484.CrystalFull
