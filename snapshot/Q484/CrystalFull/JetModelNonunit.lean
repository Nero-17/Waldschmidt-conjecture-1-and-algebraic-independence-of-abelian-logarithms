import Q484.Crystal.TraceTransportRamified

namespace Q484.CrystalFull
open Q484.Crystal

variable {ℓ r : ℕ} {R₀ τ K k : Type*} [CommRing R₀] [NormedField K]

theorem jetModelPrime (ℓ : ℕ) [Fact ℓ.Prime] : 1 < (ℓ : ℝ) := by
  exact_mod_cast (Fact.out : ℓ.Prime).one_lt

theorem jetModelNonunit [Fact ℓ.Prime] (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ)) : ¬ IsUnit (ℓ:R₀) := by
  intro h
  obtain ⟨x,hx⟩ := isUnit_iff_exists_inv.mp h
  have e := congrArg (fun z => ‖f z‖) hx
  simp only [map_mul,map_natCast,norm_mul,hπ,map_one,norm_one] at e
  have hlt : 1 / (ℓ:ℝ) < 1 := div_lt_self one_pos (jetModelPrime ℓ)
  exact (ne_of_lt ((mul_le_of_le_one_right (by positivity : 0 ≤ 1/(ℓ:ℝ)) (hf x)).trans_lt hlt)) e

theorem jetModelSeriesNonunit (τ : Type*) (hx : ¬ IsUnit (ℓ:R₀)) :
    ¬ IsUnit (ℓ : MvPowerSeries τ R₀) := by
  intro h
  apply hx
  simpa only [map_natCast] using h.map MvPowerSeries.constantCoeff

theorem jetModelBallNonunit [Fact ℓ.Prime] [IsUltrametricDist K]
    (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ)) : ¬ IsUnit (ℓ:traceTransportBall K) :=
  jetModelNonunit (traceTransportBall K).subtype (fun x => x.property) hπ

theorem jetModelResidue [Field k] [Finite k] (π : R₀ →+* k)
    (ker : RingHom.ker π = Ideal.span {(ℓ:R₀)}) (card : Nat.card k = ℓ^r) :
    1 < ℓ^r ∧ ∀ x : R₀, x^(ℓ^r)-x ∈ Ideal.span {(ℓ:R₀)} := by
  letI := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card] at card
  rw [← card,← ker]
  refine ⟨Fintype.one_lt_card_iff_nontrivial.mpr inferInstance,?_⟩
  intro x
  rw [RingHom.mem_ker,map_sub,map_pow,FiniteField.pow_card,sub_self]

end Q484.CrystalFull
