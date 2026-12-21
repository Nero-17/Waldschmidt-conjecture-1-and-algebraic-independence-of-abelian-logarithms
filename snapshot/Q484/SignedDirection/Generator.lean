import Q484.Mixed.LogKernel

namespace Q484.Signed
open Q484.Mixed Filter Topology

private theorem generator_power_ne (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 0 < n) (z : ℤ) :
    (1 + (p : ℚ)) ^ n ≠ (p : ℚ) ^ z := by
  have hp' : 1 < (p : ℚ) := by exact_mod_cast hp.one_lt
  intro he
  by_cases hz : 0 < z
  · lift z to ℕ using hz.le
    rw [zpow_natCast] at he
    have he' : (1 + p) ^ n = p ^ z := by exact_mod_cast he
    have hd : p ∣ (1 + p) ^ n := by
      rw [he']
      exact dvd_pow_self _ (by omega)
    have h₁ : p ∣ 1 := by
      simpa using Nat.dvd_sub (hp.dvd_of_dvd_pow hd) (dvd_refl p)
    exact hp.not_dvd_one h₁
  · have hle : (p : ℚ) ^ z ≤ 1 := by
      have hz' : -z = ((-z).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      rw [← neg_neg z, zpow_neg, hz', zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hp'.le)
    have hgt : 1 < (1 + (p : ℚ)) ^ n := one_lt_pow₀ (by linarith) hn.ne'
    exact hgt.not_ge (he.le.trans hle)

noncomputable def mordellGenerator (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ :=
  Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom
    (Units.mk0 (1 + (p : ℚ)) (by positivity))

theorem mordellGenerator_val (p : ℕ) [Fact p.Prime] :
    (mordellGenerator p : ℚ_[p]) = 1 + p := by
  change algebraMap ℚ ℚ_[p] (1 + (p : ℚ)) = _
  rw [map_add, map_one, map_natCast]

/-- Restriction to rational units allows the local logarithm kernel theorem
to be applied without any algebraicity assumption on the full p-adic field. -/
theorem mordellGeneratorLog_ne_zero {L : Type*} [Field L] [CharZero L]
    (p : ℕ) [hp : Fact p.Prime] {l : ℚ_[p]ˣ →* Multiplicative ℚ_[p]}
    (hl : NormalizedLog p (RingHom.id ℚ_[p]) l) (incl : ℚ_[p] →ₐ[ℚ] L) :
    incl (l (mordellGenerator p)).toAdd ≠ 0 := by
  let f := l.comp (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom)
  have hf : NormalizedLog p (algebraMap ℚ ℚ_[p]) f := by
    unfold NormalizedLog at hl ⊢
    filter_upwards [hl] with d hd
    intro x z hx
    exact hd (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom x) z hx
  let u := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  let x := Units.mk0 (1 + (p : ℚ)) (by positivity)
  intro h
  have hx : f x = 1 := by
    apply Multiplicative.toAdd.injective
    exact incl.injective (h.trans (map_zero incl).symm)
  obtain ⟨n,hn,z,hz⟩ := (hf.kill_iff u rfl x).mp hx
  have he := congrArg (fun y : ℚˣ => (y : ℚ)) hz
  simp only [Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val] at he
  exact generator_power_ne p hp.out n hn z he

#print axioms mordellGeneratorLog_ne_zero
end Q484.Signed
