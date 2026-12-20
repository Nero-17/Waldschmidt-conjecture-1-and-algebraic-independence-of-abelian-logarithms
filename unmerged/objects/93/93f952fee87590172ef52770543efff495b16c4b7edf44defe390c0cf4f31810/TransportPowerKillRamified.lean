import Q484.CrystalFull.TransportPowerKillResidueCoeff
import Q484.SingleCrystal.TransportPowerKillGraph
namespace Q484.Crystal
open Q484.SingleCrystal Filter MvPolynomial IsLocalRing
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    {ι σ : Type*} [Finite ι] {p r : ℕ}

theorem transport_ramified_graph (hp : p.Prime) (hq : 1 < p^r)
    (P D Q E : ι → MvPolynomial σ (traceTransportBall K))
    (hP : ∀ i, MvPolynomial.map (residue (traceTransportBall K)) (P i) =
      MvPolynomial.map (residue (traceTransportBall K)) (Q i))
    (hD : ∀ i, MvPolynomial.map (residue (traceTransportBall K)) (D i) =
      MvPolynomial.map (residue (traceTransportBall K)) (E i))
    (hQ : ∀ i j, ‖((Q i).coeff j : K) ^ (p^r) - ((Q i).coeff j : K)‖ < 1)
    (hE : ∀ i j, ‖((E i).coeff j : K) ^ (p^r) - ((E i).coeff j : K)‖ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Type*} [CommRing S] [CharP S p]
      (f : traceTransportBall K →+* S) (a : σ → S) (i : ι) (x y : S),
      x * eval₂ f a (D i) = eval₂ f a (P i) →
      y * eval₂ f (fun j => a j^(p^r)) (E i) = eval₂ f (fun j => a j^(p^r)) (Q i) →
      IsUnit (eval₂ f a (D i)) →
      x^(p^(r*(n+1))) = y^(p^(r*n)) := by
  filter_upwards [transportPowerKillPoly hp hq P Q (fun i => transport_residue_coeff_norm (hP i)),
    transportPowerKillPoly hp hq D E (fun i => transport_residue_coeff_norm (hD i)),
    transportPowerKillCommute hp hq Q hQ,transportPowerKillCommute hp hq E hE]
    with n hn hd hc he S _ _ f a i x y hx hy hu
  have eqP := congrArg (fun z : S => z^(p^r)) (hn f a i)
  have eqD := congrArg (fun z : S => z^(p^r)) (hd f a i)
  have step (z : S) : (z^((p^r)^n))^(p^r) = z^((p^r)^(n+1)) := by rw [pow_succ,pow_mul]
  simp only [step] at eqP eqD
  rw [pow_mul,pow_mul]
  apply (hu.pow ((p^r)^(n+1))).mul_right_cancel
  rw [← mul_pow,hx,eqP,hc f a i,eqD,he f a i,← mul_pow,hy]

#print axioms transport_ramified_graph
end Q484.Crystal
