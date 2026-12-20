import Q484.CrystalFull.TransportLiftSquareFixed
namespace Q484.Crystal
open Filter MvPolynomial
universe u
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    {O k : Type*} [CommRing O] [Field k] [Finite k] {p r d : ℕ} [Fact p.Prime]

theorem transport_fixed_open_four (π : O →+* k)
    (ker : RingHom.ker π = Ideal.span {(p:O)}) (card : Nat.card k = p^d)
    (dvd : d ∣ r) (hq : 1 < p^r) (f : O →+* traceTransportBall K)
    (u : Fin 4 → MvPolynomial (Fin 2) (traceTransportBall K))
    (v : Fin 4 → MvPolynomial (Fin 2) O)
    (h : ∀ i j, ‖((u i).coeff j : K) - (f ((v i).coeff j) : K)‖ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {R : Type u} [CommRing R] (ρ : traceTransportBall K →+* R)
      (I : Ideal R), (p:R) ∈ I → ∀ i j,
      (MvPolynomial.map ρ (MvPolynomial.map f (v i))).coeff j -
        (MvPolynomial.map ρ (u i)).coeff j ^ (p^(r*n)) ∈ I := by
  filter_upwards [transport_fraction_coefficients (Fact.out : p.Prime) hq u
    (fun i => MvPolynomial.map f (v i)) (by simpa only [coeff_map] using h)
    (fun i => transport_fixed_polynomial π ker card dvd f (v i))] with n hn
  intro R _ ρ I hp i j
  have le : Ideal.span {(p:traceTransportBall K)} ≤ I.comap ρ := by
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change ρ (p:traceTransportBall K) ∈ I
    rwa [map_natCast]
  rw [coeff_map,coeff_map ρ,← map_pow,← map_sub]
  exact le (hn i j)
#print axioms transport_fixed_open_four
end Q484.Crystal
