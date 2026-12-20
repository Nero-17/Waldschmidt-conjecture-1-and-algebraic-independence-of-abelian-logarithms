import Q484.CrystalFull.TransportPowerKillModPair
import Q484.CrystalFull.TransportFractionPush
import Q484.CrystalFull.TransportLiftSquareFixed
import Q484.CrystalFull.TransportFractionCoefficients
namespace Q484.Crystal
open Filter MvPolynomial
universe u
variable {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K] {p r : ℕ}
set_option maxHeartbeats 1700000
theorem transport_fraction_all_mod (hp : p.Prime) (hq : 1 < p^r)
    (P D P' D' : Fin 2 → MvPolynomial (Fin 2) (traceTransportBall K))
    (hP : ∀ i j, ‖((P i).coeff j : K) - ((P' i).coeff j : K)‖ < 1)
    (hD : ∀ i j, ‖((D i).coeff j : K) - ((D' i).coeff j : K)‖ < 1)
    (vP : ∀ i j, (P' i).coeff j ^ (p^r) - (P' i).coeff j ∈ Ideal.span {(p:traceTransportBall K)})
    (vD : ∀ i j, (D' i).coeff j ^ (p^r) - (D' i).coeff j ∈ Ideal.span {(p:traceTransportBall K)}) :
    ∀ᶠ m : ℕ in atTop, ∀ {R U V : Type u} [CommRing R] [CommRing U] [CommRing V]
      [Algebra R U] [Algebra R V] (π : traceTransportBall K →+* R)
      (s t : Fin 2 → U) (s' t' : Fin 2 → V),
      (∀ i, t i * eval₂ ((algebraMap R U).comp π) s (D i) = eval₂ ((algebraMap R U).comp π) s (P i)) →
      (∀ i, t' i * eval₂ ((algebraMap R V).comp π) s' (D' i) - eval₂ ((algebraMap R V).comp π) s' (P' i) ∈ (Ideal.span {(p:R)}).map (algebraMap R V)) →
      (∀ i, IsUnit (eval₂ ((algebraMap R U).comp π) s (D i))) →
      TransportChartFractions' (Ideal.span {(p:R)}) (p^(r*m)) s t s' t' := by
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
#print axioms transport_fraction_all_mod

variable {S k A W R Y : Type u} [CommRing S] [CommRing k] [CommRing A]
  [CommRing W] [CommRing R] [CommRing Y] [Algebra k A] [Algebra A W] [Algebra R Y]

theorem transport_fraction_mod_push (δ : S →+* k) (β : S →+* R)
    (s : Fin 2 → A) (w : Fin 2 → W) (a b : Fin 2 → Y) (I : Ideal R)
    (g : W →+* Y ⧸ (I.map (algebraMap R Y)))
    (hc : ∀ z, g (algebraMap A W (algebraMap k A (δ z))) =
      Ideal.Quotient.mk _ (algebraMap R Y (β z)))
    (hs : ∀ i, g (algebraMap A W (s i)) = Ideal.Quotient.mk _ (a i))
    (hw : ∀ i, g (w i) = Ideal.Quotient.mk _ (b i))
    (P D : Fin 2 → MvPolynomial (Fin 2) S)
    (h : ∀ i, w i * algebraMap A W (eval₂Hom (algebraMap k A) s (map δ (D i))) =
      algebraMap A W (eval₂Hom (algebraMap k A) s (map δ (P i)))) (i : Fin 2) :
    b i * eval₂ ((algebraMap R Y).comp β) a (D i) - eval₂ ((algebraMap R Y).comp β) a (P i)
      ∈ I.map (algebraMap R Y) := by
  let π := Ideal.Quotient.mk (I.map (algebraMap R Y))
  have e : ((g.comp (algebraMap A W)).comp (eval₂Hom (algebraMap k A) s)).comp (map δ) =
      π.comp (eval₂Hom ((algebraMap R Y).comp β) a) := by
    ext <;> simp [hc,hs,π]
  have ev (T : MvPolynomial (Fin 2) S) :
      g (algebraMap A W (eval₂Hom (algebraMap k A) s (map δ T))) =
        π (eval₂ ((algebraMap R Y).comp β) a T) := DFunLike.congr_fun e T
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π _ = 0
  rw [map_sub,map_mul,← ev,← ev,← show g (w i) = π (b i) from hw i,← map_mul,h,sub_self]
end Q484.Crystal


