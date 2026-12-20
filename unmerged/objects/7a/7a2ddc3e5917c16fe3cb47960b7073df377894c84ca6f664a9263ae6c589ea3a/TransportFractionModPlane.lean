import Q484.CrystalFull.TransportFractionMod
namespace Q484.Crystal
open MvPolynomial
universe u
variable {R k U V W : Type u} [CommRing R] [CommRing k]
  [CommRing U] [CommRing V] [CommRing W] [Algebra R k]
set_option maxHeartbeats 1800000

theorem transport_fraction_mod_affine
    (X : WeierstrassCurve.Affine R) (Y : WeierstrassCurve.Affine k)
    (eq : Y = X.map (algebraMap R k))
    (sur : Function.Surjective (algebraMap R k))
    (D : MvPolynomial (Fin 2) R) (E : MvPolynomial (Fin 2) k)
    (hD : map (algebraMap R k) D = E)
    [Algebra (WeierstrassCurve.Affine.CoordinateRing X) U] [Algebra (WeierstrassCurve.Affine.CoordinateRing Y) W] [Algebra (WeierstrassCurve.Affine.CoordinateRing (X.map (algebraMap R k))) V]
    [IsLocalization.Away ((eval₂Hom (algebraMap R (WeierstrassCurve.Affine.CoordinateRing X)) ![traceFrobX X,traceFrobY X]) D) U]
    [IsLocalization.Away ((eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing Y)) ![traceFrobX Y,traceFrobY Y]) E) W]
    [IsLocalization.Away ((eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing (X.map (algebraMap R k)))) ![traceFrobX (X.map (algebraMap R k)),traceFrobY (X.map (algebraMap R k))]) (map (algebraMap R k) D)) V] :
    ∃ (g : U →+* V) (j : W →+* V),
      (∀ p, g (algebraMap (WeierstrassCurve.Affine.CoordinateRing X) U ((eval₂Hom (algebraMap R (WeierstrassCurve.Affine.CoordinateRing X)) ![traceFrobX X,traceFrobY X]) p)) = algebraMap (WeierstrassCurve.Affine.CoordinateRing (X.map (algebraMap R k))) V ((eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing (X.map (algebraMap R k)))) ![traceFrobX (X.map (algebraMap R k)),traceFrobY (X.map (algebraMap R k))]) (map (algebraMap R k) p))) ∧
      (∀ p, j (algebraMap (WeierstrassCurve.Affine.CoordinateRing Y) W ((eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing Y)) ![traceFrobX Y,traceFrobY Y]) p)) = algebraMap (WeierstrassCurve.Affine.CoordinateRing (X.map (algebraMap R k))) V ((eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing (X.map (algebraMap R k)))) ![traceFrobX (X.map (algebraMap R k)),traceFrobY (X.map (algebraMap R k))]) (p))) ∧
      ∀ (t : Fin 2 → U) (w : Fin 2 → W), (∀ i, g (t i) = j (w i)) →
    ∃ (P D₀ : Fin 2 → MvPolynomial (Fin 2) R) (T E₀ : Fin 2 → MvPolynomial (Fin 2) k),
      (∀ i, map (algebraMap R k) (P i) = (T i)) ∧ (∀ i, map (algebraMap R k) (D₀ i) = (E₀ i)) ∧
      (∀ i, t i * algebraMap (WeierstrassCurve.Affine.CoordinateRing X) U ((eval₂Hom (algebraMap R (WeierstrassCurve.Affine.CoordinateRing X)) ![traceFrobX X,traceFrobY X]) (D₀ i)) = algebraMap (WeierstrassCurve.Affine.CoordinateRing X) U ((eval₂Hom (algebraMap R (WeierstrassCurve.Affine.CoordinateRing X)) ![traceFrobX X,traceFrobY X]) (P i))) ∧
      (∀ i, w i * algebraMap (WeierstrassCurve.Affine.CoordinateRing Y) W ((eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing Y)) ![traceFrobX Y,traceFrobY Y]) (E₀ i)) = algebraMap (WeierstrassCurve.Affine.CoordinateRing Y) W ((eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing Y)) ![traceFrobX Y,traceFrobY Y]) (T i))) ∧
      (∀ i, IsUnit (algebraMap (WeierstrassCurve.Affine.CoordinateRing X) U ((eval₂Hom (algebraMap R (WeierstrassCurve.Affine.CoordinateRing X)) ![traceFrobX X,traceFrobY X]) (D₀ i)))) := by
  have aux (Z : WeierstrassCurve.Affine k) (hZ : Y = Z) :
      ∃ l : (WeierstrassCurve.Affine.CoordinateRing Y) →+* (WeierstrassCurve.Affine.CoordinateRing Z), ∀ p,
        l ((eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing Y)) ![traceFrobX Y,traceFrobY Y]) p) = (eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing Z)) ![traceFrobX Z,traceFrobY Z]) p := by
    subst Z
    exact ⟨RingHom.id _,fun p => rfl⟩
  obtain ⟨l,hl⟩ := aux _ eq
  exact transport_fraction_mod (algebraMap R k) sur
    (eval₂Hom (algebraMap R (WeierstrassCurve.Affine.CoordinateRing X)) ![traceFrobX X,traceFrobY X]) (eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing Y)) ![traceFrobX Y,traceFrobY Y]) (eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing (X.map (algebraMap R k)))) ![traceFrobX (X.map (algebraMap R k)),traceFrobY (X.map (algebraMap R k))]) D E hD
    (traceCurveExtension X k).affine.toRingHom l (transport_plane_affine_base k X)
    hl (transport_plane_affine Y) (transport_plane_affine_kernel X k sur)

theorem transport_fraction_mod_infinity
    (X : WeierstrassCurve.Affine R) (Y : WeierstrassCurve.Affine k)
    (eq : Y = X.map (algebraMap R k))
    (sur : Function.Surjective (algebraMap R k))
    (D : MvPolynomial (Fin 2) R) (E : MvPolynomial (Fin 2) k)
    (hD : map (algebraMap R k) D = E)
    [Algebra (pdInfinityRing X) U] [Algebra (pdInfinityRing Y) W] [Algebra (pdInfinityRing (X.map (algebraMap R k))) V]
    [IsLocalization.Away ((eval₂Hom (algebraMap R (pdInfinityRing X)) ![traceFrobT X,traceFrobZ X]) D) U]
    [IsLocalization.Away ((eval₂Hom (algebraMap k (pdInfinityRing Y)) ![traceFrobT Y,traceFrobZ Y]) E) W]
    [IsLocalization.Away ((eval₂Hom (algebraMap k (pdInfinityRing (X.map (algebraMap R k)))) ![traceFrobT (X.map (algebraMap R k)),traceFrobZ (X.map (algebraMap R k))]) (map (algebraMap R k) D)) V] :
    ∃ (g : U →+* V) (j : W →+* V),
      (∀ p, g (algebraMap (pdInfinityRing X) U ((eval₂Hom (algebraMap R (pdInfinityRing X)) ![traceFrobT X,traceFrobZ X]) p)) = algebraMap (pdInfinityRing (X.map (algebraMap R k))) V ((eval₂Hom (algebraMap k (pdInfinityRing (X.map (algebraMap R k)))) ![traceFrobT (X.map (algebraMap R k)),traceFrobZ (X.map (algebraMap R k))]) (map (algebraMap R k) p))) ∧
      (∀ p, j (algebraMap (pdInfinityRing Y) W ((eval₂Hom (algebraMap k (pdInfinityRing Y)) ![traceFrobT Y,traceFrobZ Y]) p)) = algebraMap (pdInfinityRing (X.map (algebraMap R k))) V ((eval₂Hom (algebraMap k (pdInfinityRing (X.map (algebraMap R k)))) ![traceFrobT (X.map (algebraMap R k)),traceFrobZ (X.map (algebraMap R k))]) (p))) ∧
      ∀ (t : Fin 2 → U) (w : Fin 2 → W), (∀ i, g (t i) = j (w i)) →
    ∃ (P D₀ : Fin 2 → MvPolynomial (Fin 2) R) (T E₀ : Fin 2 → MvPolynomial (Fin 2) k),
      (∀ i, map (algebraMap R k) (P i) = (T i)) ∧ (∀ i, map (algebraMap R k) (D₀ i) = (E₀ i)) ∧
      (∀ i, t i * algebraMap (pdInfinityRing X) U ((eval₂Hom (algebraMap R (pdInfinityRing X)) ![traceFrobT X,traceFrobZ X]) (D₀ i)) = algebraMap (pdInfinityRing X) U ((eval₂Hom (algebraMap R (pdInfinityRing X)) ![traceFrobT X,traceFrobZ X]) (P i))) ∧
      (∀ i, w i * algebraMap (pdInfinityRing Y) W ((eval₂Hom (algebraMap k (pdInfinityRing Y)) ![traceFrobT Y,traceFrobZ Y]) (E₀ i)) = algebraMap (pdInfinityRing Y) W ((eval₂Hom (algebraMap k (pdInfinityRing Y)) ![traceFrobT Y,traceFrobZ Y]) (T i))) ∧
      (∀ i, IsUnit (algebraMap (pdInfinityRing X) U ((eval₂Hom (algebraMap R (pdInfinityRing X)) ![traceFrobT X,traceFrobZ X]) (D₀ i)))) := by
  have aux (Z : WeierstrassCurve.Affine k) (hZ : Y = Z) :
      ∃ l : (pdInfinityRing Y) →+* (pdInfinityRing Z), ∀ p,
        l ((eval₂Hom (algebraMap k (pdInfinityRing Y)) ![traceFrobT Y,traceFrobZ Y]) p) = (eval₂Hom (algebraMap k (pdInfinityRing Z)) ![traceFrobT Z,traceFrobZ Z]) p := by
    subst Z
    exact ⟨RingHom.id _,fun p => rfl⟩
  obtain ⟨l,hl⟩ := aux _ eq
  exact transport_fraction_mod (algebraMap R k) sur
    (eval₂Hom (algebraMap R (pdInfinityRing X)) ![traceFrobT X,traceFrobZ X]) (eval₂Hom (algebraMap k (pdInfinityRing Y)) ![traceFrobT Y,traceFrobZ Y]) (eval₂Hom (algebraMap k (pdInfinityRing (X.map (algebraMap R k)))) ![traceFrobT (X.map (algebraMap R k)),traceFrobZ (X.map (algebraMap R k))]) D E hD
    (traceCurveExtension X k).infinity.toRingHom l (transport_plane_infinity_base k X)
    hl (transport_plane_infinity Y) (transport_plane_infinity_kernel X k sur)

end Q484.Crystal
