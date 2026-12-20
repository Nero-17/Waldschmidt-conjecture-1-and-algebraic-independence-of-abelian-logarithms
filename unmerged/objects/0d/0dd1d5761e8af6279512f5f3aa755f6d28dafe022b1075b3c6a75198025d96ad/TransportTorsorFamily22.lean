import Q484.CrystalFull.TransportPowerKillResidueCoeff
namespace Q484.Crystal
open Filter MvPolynomial IsLocalRing Q484.CrystalFull
universe u
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable [CharZero K] {O k : Type*} [CommRing O] [Field k] [Finite k] {p r d : ℕ} [Fact p.Prime]
theorem transport_fixed_open_family22 {ι : Type*} [Finite ι] (π : O →+* k)
    (ker : RingHom.ker π = Ideal.span {(p:O)}) (card : Nat.card k = p^d)
    (dvd : d ∣ r) (hq : 1 < p^r) (f : O →+* traceTransportBall K)
    (u : ι → Fin 4 → MvPolynomial (Fin 2) (traceTransportBall K))
    (v : Fin 4 → MvPolynomial (Fin 2) O)
    (h : ∀ a i, MvPolynomial.map (residue (traceTransportBall K)) (u a i) =
      MvPolynomial.map (residue (traceTransportBall K)) (MvPolynomial.map f (v i))) :
    ∀ᶠ n : ℕ in atTop, ∀ {R : Type u} [CommRing R] (ρ : traceTransportBall K →+* R)
      (I : Ideal R), (p:R) ∈ I → ∀ a i j,
      (MvPolynomial.map ρ (MvPolynomial.map f (v i))).coeff j -
        (MvPolynomial.map ρ (u a i)).coeff j ^ (p^(r*n)) ∈ I := by
  have all : ∀ᶠ n : ℕ in atTop, ∀ a, ∀ {R : Type u} [CommRing R] (ρ : traceTransportBall K →+* R)
      (I : Ideal R), (p:R) ∈ I → ∀ i j,
      (MvPolynomial.map ρ (MvPolynomial.map f (v i))).coeff j -
        (MvPolynomial.map ρ (u a i)).coeff j ^ (p^(r*n)) ∈ I :=
    Filter.eventually_all.mpr (fun a => transport_fixed_open_residue π ker card dvd hq f (u a) v (h a))
  filter_upwards [all] with n hn
  intro R _ ρ I hp a
  exact hn a ρ I hp
#print axioms transport_fixed_open_family22
end Q484.Crystal
