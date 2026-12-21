import JActualHeightScalarFrob
namespace Q484.Crystal
set_option maxHeartbeats 4000000

theorem actualIntegerRelated {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (E : WeierstrassCurve.Affine ℤ) (f : ℤ →+* R) :
    TraceFrobRelated p 1 (E.map f) (E.map f) := by
  have rel (x : ℤ) : f x - (f x)^(p^1) ∈ Ideal.span {(p:R)} := by
    have hd : (p : ℤ) ∣ x - x^p := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub, Int.cast_pow, ZMod.pow_card, sub_self]
    obtain ⟨m,hm⟩ := hd
    rw [pow_one, ← map_pow, ← map_sub, hm, map_mul, map_natCast]
    exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  exact ⟨rel E.a₁, rel E.a₂, rel E.a₃, rel E.a₄, rel E.a₆⟩

theorem actualGoodModelScalarFrob {p : ℕ} [Fact p.Prime]
    {R S K : Type} [CommRing R] [CommRing S] [Field K]
    [Algebra ℤ_[p] R] [Algebra ℤ_[p] S]
    [IsAdicComplete (Ideal.span {(p:R)}) R] [IsAdicComplete (Ideal.span {(p:S)}) S]
    (hu : ¬ IsUnit (p:R)) (hv : ¬ IsUnit (p:S))
    (f : R →+* S) (g : R →+* ℚ_[p]) (ι : ℚ_[p] →+* K) (j : S →+* K)
    (square : j.comp f = ι.comp g)
    (E : WeierstrassCurve.Affine ℤ) (base : ℤ →+* R) [(E.map base).IsElliptic] :
    let A := E.map base
    let a := actualIntegerRelated (p := p) E base
    let u := -((g A.a₁)^2 + 4 * g A.a₂) / 12
    let v := -((j (f A.a₁))^2 + 4 * j (f A.a₂)) / 12
    let F₀ := traceGauge u * (a.matrix hu).map g * traceGauge (-u)
    traceGauge v * ((a.map f).matrix hv).map j * traceGauge (-v) = F₀.map ι :=
  actualScalarFrob hu hv f g ι j square (actualIntegerRelated E base)

end Q484.Crystal

