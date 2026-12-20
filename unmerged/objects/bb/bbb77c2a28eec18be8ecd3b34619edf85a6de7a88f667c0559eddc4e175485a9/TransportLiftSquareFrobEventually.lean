import Q484.CrystalFull.TransportLiftSquareFrobPair
import Q484.CrystalFull.TransportFractionCoefficients
namespace Q484.Crystal
open Filter MvPolynomial
universe u
variable {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K] {p r : ℕ}
set_option maxHeartbeats 3500000

theorem transport_frob_eventually [Fact p.Prime] (hq : 1 < p^r)
    (u v : Bool → MvPolynomial (Fin 2) (traceTransportBall K))
    (h : ∀ i j, ‖((u i).coeff j : K) - ((v i).coeff j : K)‖ < 1)
    (hv : ∀ i j, (v i).coeff j ^ (p^r) - (v i).coeff j ∈ Ideal.span {(p:traceTransportBall K)}) :
    ∀ᶠ k : ℕ in atTop, ∀ (R : Type u) [CommRing R] (π : traceTransportBall K →+* R)
      (I : Ideal R) (g : DividedPowers I) (hp : (p:R) ∈ I)
      (m : R) (hm : I = Ideal.span {m}) (n : ℕ) (hn : (p:R)^n = 0)
      (A W : WeierstrassCurve.Affine R) (P : TraceFrobAction g (p^n) A W (p^(r*k))),
    (∀ (U X : Type u) [CommRing U] [CommRing X] [Algebra R U] [Algebra R X]
    [Algebra W.CoordinateRing U] [Algebra A.CoordinateRing X]
    [IsScalarTower R W.CoordinateRing U] [IsScalarTower R A.CoordinateRing X]
    (d : A.CoordinateRing) (e : W.CoordinateRing) [IsLocalization.Away d X] [IsLocalization.Away e U]
    (hd : eval₂ (algebraMap R A.CoordinateRing) ![traceFrobX A,traceFrobY A] (MvPolynomial.map π (u false)) = d)
    (he : eval₂ (algebraMap R W.CoordinateRing) ![traceFrobX W,traceFrobY W] (MvPolynomial.map π (v false)) = e),
    ∃ F : U →ₐ[R] X, (∀ z, F (algebraMap W.CoordinateRing U z) =
      algebraMap A.CoordinateRing X (P.cover.left.f P.start z)) ∧
      let π := Ideal.Quotient.mk (I.map (algebraMap R X))
      π (F (algebraMap W.CoordinateRing U (traceFrobX W))) = π ((algebraMap A.CoordinateRing X (traceFrobX A))^(p^(r*k))) ∧
      π (F (algebraMap W.CoordinateRing U (traceFrobY W))) = π ((algebraMap A.CoordinateRing X (traceFrobY A))^(p^(r*k)))) ∧
    (∀ (U X : Type u) [CommRing U] [CommRing X] [Algebra R U] [Algebra R X]
    [Algebra (pdInfinityRing W) U] [Algebra (pdInfinityRing A) X]
    [IsScalarTower R (pdInfinityRing W) U] [IsScalarTower R (pdInfinityRing A) X]
    (d : (pdInfinityRing A)) (e : (pdInfinityRing W)) [IsLocalization.Away d X] [IsLocalization.Away e U]
    (hd : eval₂ (algebraMap R (pdInfinityRing A)) ![traceFrobT A,traceFrobZ A] (MvPolynomial.map π (u true)) = d)
    (he : eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] (MvPolynomial.map π (v true)) = e),
    ∃ F : U →ₐ[R] X, (∀ z, F (algebraMap (pdInfinityRing W) U z) =
      algebraMap (pdInfinityRing A) X (P.cover.right.f P.stop z)) ∧
      let π := Ideal.Quotient.mk (I.map (algebraMap R X))
      π (F (algebraMap (pdInfinityRing W) U (traceFrobT W))) = π ((algebraMap (pdInfinityRing A) X (traceFrobT A))^(p^(r*k))) ∧
      π (F (algebraMap (pdInfinityRing W) U (traceFrobZ W))) = π ((algebraMap (pdInfinityRing A) X (traceFrobZ A))^(p^(r*k)))) := by
  filter_upwards [transport_fraction_coefficients (Fact.out : p.Prime) hq u v h hv] with k hk
  intro R _ π I g hp m hm n hn A W P
  have hc (i : Bool) (j : Fin 2 →₀ ℕ) :
      (MvPolynomial.map π (v i)).coeff j - ((MvPolynomial.map π (u i)).coeff j)^(p^(r*k)) ∈ I := by
    rw [coeff_map,coeff_map,← map_pow,← map_sub]
    have le : Ideal.span {(p:traceTransportBall K)} ≤ I.comap π := by
      apply Ideal.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      change π (p:traceTransportBall K) ∈ I
      rw [map_natCast]
      exact hp
    exact le (hk i j)
  constructor
  · intro U X _ _ _ _ _ _ _ _ d e _ _ hd he
    exact transport_frob_left hp m hm hn P d e _ _ (hc false) hd he
  · intro U X _ _ _ _ _ _ _ _ d e _ _ hd he
    exact transport_frob_right hp m hm hn P d e _ _ (hc true) hd he
#print axioms transport_frob_eventually
end Q484.Crystal

