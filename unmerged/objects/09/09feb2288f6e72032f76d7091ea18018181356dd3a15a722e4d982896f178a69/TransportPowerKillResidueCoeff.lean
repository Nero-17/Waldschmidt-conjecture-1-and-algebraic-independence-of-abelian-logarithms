import Q484.CrystalFull.TransportPowerKillFixed
import Q484.CrystalFull.JetModelBall
namespace Q484.Crystal
open Filter MvPolynomial IsLocalRing Q484.CrystalFull
universe u
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {σ : Type*} {P Q : MvPolynomial σ (traceTransportBall K)}

theorem transport_residue_coeff_iff :
    MvPolynomial.map (residue (traceTransportBall K)) P =
      MvPolynomial.map (residue (traceTransportBall K)) Q ↔
      ∀ j, ‖(P.coeff j : K) - (Q.coeff j : K)‖ < 1 := by
  constructor
  · intro he j
    apply (jetModelBall_residue_eq_iff _ _).mp
    simpa only [coeff_map] using congrArg (fun T : MvPolynomial σ (ResidueField (traceTransportBall K)) => T.coeff j) he
  · intro h
    ext j
    rw [coeff_map,coeff_map]
    exact (jetModelBall_residue_eq_iff _ _).mpr (h j)

theorem transport_residue_coeff_norm
    (he : MvPolynomial.map (residue (traceTransportBall K)) P =
      MvPolynomial.map (residue (traceTransportBall K)) Q) (j : σ →₀ ℕ) :
    ‖(P.coeff j : K) - (Q.coeff j : K)‖ < 1 := transport_residue_coeff_iff.mp he j

variable [CharZero K] {O k : Type*} [CommRing O] [Field k] [Finite k] {p r d : ℕ} [Fact p.Prime]
theorem transport_fixed_open_residue (π : O →+* k)
    (ker : RingHom.ker π = Ideal.span {(p:O)}) (card : Nat.card k = p^d)
    (dvd : d ∣ r) (hq : 1 < p^r) (f : O →+* traceTransportBall K)
    (u : Fin 4 → MvPolynomial (Fin 2) (traceTransportBall K))
    (v : Fin 4 → MvPolynomial (Fin 2) O)
    (h : ∀ i, MvPolynomial.map (residue (traceTransportBall K)) (u i) =
      MvPolynomial.map (residue (traceTransportBall K)) (MvPolynomial.map f (v i))) :
    ∀ᶠ n : ℕ in atTop, ∀ {R : Type u} [CommRing R] (ρ : traceTransportBall K →+* R)
      (I : Ideal R), (p:R) ∈ I → ∀ i j,
      (MvPolynomial.map ρ (MvPolynomial.map f (v i))).coeff j -
        (MvPolynomial.map ρ (u i)).coeff j ^ (p^(r*n)) ∈ I := by
  apply transport_fixed_open_four π ker card dvd hq f u v
  intro i j
  simpa only [coeff_map] using transport_residue_coeff_norm (h i) j

#print axioms transport_residue_coeff_norm
#print axioms transport_fixed_open_residue
end Q484.Crystal
