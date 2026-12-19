import Q484.CrystalFull.TransportShiftConnection
import Q484.CrystalFull.TransportShiftPolynomial

namespace Q484.CrystalFull
open Q484.Crystal MvPowerSeries WeierstrassCurve
universe u
variable {τ R K : Type u} [CommRing R] [NormedField K] [CharZero K]
    {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries τ R)}) (MvPowerSeries τ R)]

theorem transportShift_inverse (n : ℕ) (hn : n ≠ 0) :
    (n:MvPowerSeries τ K) * C (n:K)⁻¹ = 1 := by
  rw [← map_natCast (C : K →+* MvPowerSeries τ K),← map_mul,
    mul_inv_cancel₀ (by exact_mod_cast hn : (n:K) ≠ 0),map_one]

theorem transportShift_scale (n : ℕ) (hn : n ≠ 0) (P : MvPolynomial τ K) :
    let v := MvPolynomial.aeval (X : τ → MvPowerSeries τ K)
    (n:MvPowerSeries τ K) * v (P * MvPolynomial.C (n:K)⁻¹) = v P := by
  intro v
  unfold v
  rw [map_mul,MvPolynomial.aeval_C,mul_left_comm]
  change _ * ((n:MvPowerSeries τ K) * C (n:K)⁻¹) = _
  rw [transportShift_inverse n hn,mul_one]

set_option maxHeartbeats 2600000 in
theorem transportShift_system (J₀ : WeierstrassCurve.Affine (MvPowerSeries τ R))
    [J₀.IsElliptic] (hu : ¬ IsUnit (p:MvPowerSeries τ R)) (f : R →+* K)
    (W : WeierstrassCurve (MvPolynomial τ K))
    (eq : J₀.map (MvPowerSeries.map f) =
      W.map (MvPolynomial.aeval (X : τ → MvPowerSeries τ K)).toRingHom) :
    let c := W.b₂ * MvPolynomial.C (12:K)⁻¹
    let U := W.c₄ * MvPolynomial.C (12:K)⁻¹
    let V := W.c₆ * MvPolynomial.C (216:K)⁻¹
    let M := fun k : τ => (traceCompleteConnection J₀ hu
      ((pderiv k : Derivation R (MvPowerSeries τ R) (MvPowerSeries τ R)).restrictScalars ℤ_[p])).map
        (MvPowerSeries.map f)
    ∀ k, MvPolynomial.aeval (X : τ → MvPowerSeries τ K) (U^3-27*V^2) • M k =
      (jetShiftNumerator c U V k).map (MvPolynomial.aeval (X : τ → MvPowerSeries τ K)) := by
  intro c U V M k
  have e₂ := congrArg WeierstrassCurve.b₂ eq
  have e₄ := congrArg WeierstrassCurve.c₄ eq
  have e₆ := congrArg WeierstrassCurve.c₆ eq
  simp only [Affine.map,map_b₂,map_c₄,map_c₆] at e₂ e₄ e₆
  rw [transportShift_numerator,map_sub,map_pow,map_mul _ (27:MvPolynomial τ K) (V^2),
    map_ofNat,map_pow]
  apply transportShift_connection J₀ hu
    ((pderiv k : Derivation R (MvPowerSeries τ R) (MvPowerSeries τ R)).restrictScalars ℤ_[p])
    (MvPowerSeries.map f) (pderiv k) (fun x => (trace_transport_power_deriv_map f k x).symm)
  · rw [e₂]
    simpa only [Nat.cast_ofNat] using! transportShift_scale 12 (by decide) W.b₂
  · rw [e₄]
    simpa only [Nat.cast_ofNat] using! transportShift_scale 12 (by decide) W.c₄
  · rw [e₆]
    simpa only [Nat.cast_ofNat] using! transportShift_scale 216 (by decide) W.c₆
  · simpa only [Nat.cast_ofNat] using transportShift_inverse (τ:=τ) (K:=K) 2 (by decide)
  · simpa only [Nat.cast_ofNat] using transportShift_inverse (τ:=τ) (K:=K) 4 (by decide)
  · simpa only [Nat.cast_ofNat] using transportShift_inverse (τ:=τ) (K:=K) 6 (by decide)

end Q484.CrystalFull
