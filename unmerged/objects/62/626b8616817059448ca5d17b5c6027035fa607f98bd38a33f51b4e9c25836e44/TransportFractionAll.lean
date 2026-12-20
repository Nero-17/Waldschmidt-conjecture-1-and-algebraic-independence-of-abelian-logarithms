import Q484.CrystalFull.TransportFractionCoefficients
namespace Q484.Crystal
open Filter MvPolynomial
universe u
variable {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K] {p r : ℕ}
set_option maxHeartbeats 1700000
theorem transport_fraction_all (hp : p.Prime) (hq : 1 < p^r)
    (P D P' D' : Fin 2 → MvPolynomial (Fin 2) (traceTransportBall K))
    (hP : ∀ i j, ‖((P i).coeff j : K) - ((P' i).coeff j : K)‖ < 1)
    (hD : ∀ i j, ‖((D i).coeff j : K) - ((D' i).coeff j : K)‖ < 1)
    (vP : ∀ i j, (P' i).coeff j ^ (p^r) - (P' i).coeff j ∈ Ideal.span {(p:traceTransportBall K)})
    (vD : ∀ i j, (D' i).coeff j ^ (p^r) - (D' i).coeff j ∈ Ideal.span {(p:traceTransportBall K)}) :
    ∀ᶠ m : ℕ in atTop, ∀ {R U V : Type u} [CommRing R] [CommRing U] [CommRing V]
      [Algebra R U] [Algebra R V] (π : traceTransportBall K →+* R)
      (s t : Fin 2 → U) (s' t' : Fin 2 → V),
      (∀ i, t i * eval₂ ((algebraMap R U).comp π) s (D i) = eval₂ ((algebraMap R U).comp π) s (P i)) →
      (∀ i, t' i * eval₂ ((algebraMap R V).comp π) s' (D' i) = eval₂ ((algebraMap R V).comp π) s' (P' i)) →
      (∀ i, IsUnit (eval₂ ((algebraMap R U).comp π) s (D i))) →
      TransportChartFractions (Ideal.span {(p:R)}) (p^(r*m)) s t s' t' := by
  filter_upwards [transport_fraction_coefficients hp hq P P' hP vP,
    transport_fraction_coefficients hp hq D D' hD vD] with m pm dm R U V _ _ _ _ _ π s t s' t' e e' hd
  have push {x y : traceTransportBall K} (h : x - y ^ (p^(r*m)) ∈ Ideal.span {(p:traceTransportBall K)}) :
      π x - π y ^ (p^(r*m)) ∈ Ideal.span {(p:R)} := by
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp h
    apply Ideal.mem_span_singleton.mpr
    exact ⟨π z,by rw [← map_pow,← map_sub,hz,map_mul,map_natCast]⟩
  refine ⟨fun i => MvPolynomial.map π (P i),fun i => MvPolynomial.map π (D i),
    fun i => MvPolynomial.map π (P' i),fun i => MvPolynomial.map π (D' i),?_,?_,?_,?_,?_⟩
  · intro i j; rw [coeff_map,coeff_map]; exact push (pm i j)
  · intro i j; rw [coeff_map,coeff_map]; exact push (dm i j)
  · intro i; rw [eval₂_map,eval₂_map]; exact e i
  · intro i; rw [eval₂_map,eval₂_map]; exact e' i
  · intro i; rw [eval₂_map]; exact hd i
#print axioms transport_fraction_all
end Q484.Crystal
