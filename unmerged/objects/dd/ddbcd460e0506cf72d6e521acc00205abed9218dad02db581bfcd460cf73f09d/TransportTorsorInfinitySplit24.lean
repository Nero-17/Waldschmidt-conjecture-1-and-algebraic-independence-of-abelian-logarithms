import Q484.CrystalFull.TransportTorsorFractionSplit24
namespace Q484.Crystal
open MvPolynomial
universe u
variable {R S k U V W : Type u} [CommRing R] [CommRing S] [CommRing k]
  [CommRing U] [CommRing V] [CommRing W]
  [Algebra S k] [Algebra R k]
set_option maxHeartbeats 1800000

theorem transport_fraction_infinity_split24
    (X : WeierstrassCurve.Affine R) (Y : WeierstrassCurve.Affine S)
    (eq : Y.map (algebraMap S k) = X.map (algebraMap R k))
    (sur : Function.Surjective (algebraMap R k))
    (D : MvPolynomial (Fin 2) R) (E : MvPolynomial (Fin 2) S)
    (hD : map (algebraMap R k) D = map (algebraMap S k) E)
    [Algebra (pdInfinityRing X) U] [Algebra (pdInfinityRing Y) W] [Algebra (pdInfinityRing (X.map (algebraMap R k))) V]
    [IsLocalization.Away ((eval₂Hom (algebraMap R (pdInfinityRing X)) ![traceFrobT X,traceFrobZ X]) D) U]
    [IsLocalization.Away ((eval₂Hom (algebraMap S (pdInfinityRing Y)) ![traceFrobT Y,traceFrobZ Y]) E) W]
    [IsLocalization.Away ((eval₂Hom (algebraMap k (pdInfinityRing (X.map (algebraMap R k)))) ![traceFrobT (X.map (algebraMap R k)),traceFrobZ (X.map (algebraMap R k))]) (map (algebraMap R k) D)) V] :
    ∃ (g : U →+* V) (j : W →+* V),
      (∀ p, g (algebraMap (pdInfinityRing X) U ((eval₂Hom (algebraMap R (pdInfinityRing X)) ![traceFrobT X,traceFrobZ X]) p)) = algebraMap (pdInfinityRing (X.map (algebraMap R k))) V ((eval₂Hom (algebraMap k (pdInfinityRing (X.map (algebraMap R k)))) ![traceFrobT (X.map (algebraMap R k)),traceFrobZ (X.map (algebraMap R k))]) (map (algebraMap R k) p))) ∧
      (∀ p, j (algebraMap (pdInfinityRing Y) W ((eval₂Hom (algebraMap S (pdInfinityRing Y)) ![traceFrobT Y,traceFrobZ Y]) p)) = algebraMap (pdInfinityRing (X.map (algebraMap R k))) V ((eval₂Hom (algebraMap k (pdInfinityRing (X.map (algebraMap R k)))) ![traceFrobT (X.map (algebraMap R k)),traceFrobZ (X.map (algebraMap R k))]) (map (algebraMap S k) p))) ∧
      ∀ (t : Fin 2 → U) (w : Fin 2 → W), (∀ i, g (t i) = j (w i)) →
    ∃ (P D₀ : Fin 2 → MvPolynomial (Fin 2) R) (T E₀ : Fin 2 → MvPolynomial (Fin 2) S),
      (∀ i, map (algebraMap R k) (P i) = map (algebraMap S k) (T i)) ∧ (∀ i, map (algebraMap R k) (D₀ i) = map (algebraMap S k) (E₀ i)) ∧
      (∀ i, t i * algebraMap (pdInfinityRing X) U ((eval₂Hom (algebraMap R (pdInfinityRing X)) ![traceFrobT X,traceFrobZ X]) (D₀ i)) = algebraMap (pdInfinityRing X) U ((eval₂Hom (algebraMap R (pdInfinityRing X)) ![traceFrobT X,traceFrobZ X]) (P i))) ∧
      (∀ i, w i * algebraMap (pdInfinityRing Y) W ((eval₂Hom (algebraMap S (pdInfinityRing Y)) ![traceFrobT Y,traceFrobZ Y]) (E₀ i)) = algebraMap (pdInfinityRing Y) W ((eval₂Hom (algebraMap S (pdInfinityRing Y)) ![traceFrobT Y,traceFrobZ Y]) (T i))) ∧
      (∀ i, IsUnit (algebraMap (pdInfinityRing X) U ((eval₂Hom (algebraMap R (pdInfinityRing X)) ![traceFrobT X,traceFrobZ X]) (D₀ i)))) := by
  have aux (Z : WeierstrassCurve.Affine k) (hZ : Y.map (algebraMap S k) = Z) :
      ∃ l : (pdInfinityRing Y) →+* (pdInfinityRing Z), ∀ p,
        l ((eval₂Hom (algebraMap S (pdInfinityRing Y)) ![traceFrobT Y,traceFrobZ Y]) p) = (eval₂Hom (algebraMap k (pdInfinityRing Z)) ![traceFrobT Z,traceFrobZ Z]) (map (algebraMap S k) p) := by
    subst Z
    refine ⟨(traceCurveExtension Y k).infinity.toRingHom,fun p => ?_⟩
    exact transport_plane_infinity_base k Y p
  obtain ⟨l,hl⟩ := aux _ eq
  exact transport_fraction_natural_split24 (algebraMap R k) (algebraMap S k) sur
    (eval₂Hom (algebraMap R (pdInfinityRing X)) ![traceFrobT X,traceFrobZ X]) (eval₂Hom (algebraMap S (pdInfinityRing Y)) ![traceFrobT Y,traceFrobZ Y]) (eval₂Hom (algebraMap k (pdInfinityRing (X.map (algebraMap R k)))) ![traceFrobT (X.map (algebraMap R k)),traceFrobZ (X.map (algebraMap R k))]) D E hD
    (traceCurveExtension X k).infinity.toRingHom l (transport_plane_infinity_base k X)
    hl (transport_plane_infinity Y) (transport_plane_infinity_kernel X k sur)

#print axioms transport_fraction_infinity_split24
end Q484.Crystal
