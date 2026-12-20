import Q484.CrystalFull.TransportOpenRepresent
import Q484.CrystalFull.TransportFractionCoefficients
import Q484.CrystalFull.TransportLiftSquareFixed
namespace Q484.Crystal
open Filter MvPolynomial
universe u
variable {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K]
    {p r d : ℕ} {O S k : Type u} [CommRing O] [CommRing S] [Field k] [Finite k]
    [Algebra O k] [Algebra S k] (hp : p.Prime) (hq : 1 < p^r)
    (α : O →+* traceTransportBall K) (β : S →+* traceTransportBall K)
    (hρ : ∀ x y, algebraMap O k x = algebraMap S k y → ‖(α x : K) - (β y : K)‖ < 1)
    (ker : RingHom.ker (algebraMap S k) = Ideal.span {(p:S)})
    (card : Nat.card k = p^d) (dvd : d ∣ r)
include hp hq hρ ker card dvd
theorem transport_open_coeff (P : MvPolynomial (Fin 2) O) (Q : MvPolynomial (Fin 2) S)
    (hPQ : map (algebraMap O k) P = map (algebraMap S k) Q) :
    ∀ᶠ m : ℕ in atTop, ∀ {R : Type u} [CommRing R] (π : traceTransportBall K →+* R) j,
      (map (π.comp β) Q).coeff j - ((map (π.comp α) P).coeff j)^(p^(r*m)) ∈
        Ideal.span {(p:R)} := by
  have h := transport_fraction_coefficients hp hq (fun _ : Unit => map α P)
    (fun _ => map β Q) (fun _ j => by
      rw [coeff_map,coeff_map]
      apply hρ
      rw [← coeff_map,← coeff_map,hPQ])
    (fun _ => transport_fixed_polynomial (algebraMap S k) ker card dvd β Q)
  filter_upwards [h] with m hm R _ π j
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (hm () j)
  apply Ideal.mem_span_singleton.mpr
  refine ⟨π z,?_⟩
  rw [← MvPolynomial.map_map,← MvPolynomial.map_map,coeff_map,coeff_map,
    ← _root_.map_pow π,← _root_.map_sub π,hz,_root_.map_mul π,map_natCast]
#print axioms transport_open_coeff
end Q484.Crystal
