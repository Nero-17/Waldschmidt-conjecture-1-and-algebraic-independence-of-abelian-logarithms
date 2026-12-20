import Q484.Mixed.ReceiveDenominator
namespace Q484.Mixed
open NumberField IsDedekindDomain Q484.Division
open scoped NumberField

theorem receiveFiniteDyadic {Base F : Type} [Field Base] [NumberField Base] [Field F] [NumberField F]
    [Algebra Base F] (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (v : ↥(primesOverFinset place (𝓞 F)))
    {x : F} {bits : ℕ} (hx : ∀ z : FinitePlace F, z x ≤ (z ((2:F)^bits))⁻¹) :
    ‖algebraMap F (receiveField F p place v) x‖ ≤ (2:ℝ)^bits := by
  let q := vPrime (NeZero.ne place) v
  have hh : FinitePlace.mk q (x * (2:F)^bits) ≤ 1 := by
    rw [map_mul]
    have hpos : 0 < FinitePlace.mk q ((2:F)^bits) := (FinitePlace.mk q).val.pos (pow_ne_zero _ (by norm_num))
    exact (mul_le_mul_of_nonneg_right (hx _) hpos.le).trans (inv_mul_cancel₀ hpos.ne').le
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at hh
  have hb := (receive_ball F p place v (x * (2:F)^bits)).mpr
    ((WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal q)).mp
      (by exact_mod_cast hh))
  let a : ℕ := 2^bits
  have ha : 0 < a := by unfold a; positivity
  have he : ‖(a : receiveField F p place v)‖ = ‖(a : ℚ_[p])‖ := by
    simpa only [map_natCast] using norm_algebraMap' (receiveField F p place v) (a : ℚ_[p])
  have hcast : (2:F)^bits = (a:F) := by simp [a]
  rw [hcast, map_mul, map_natCast, norm_mul, he] at hb
  have hp : 0 < ‖(a : ℚ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr ha.ne')
  refine le_trans ((le_div_iff₀ hp).mpr hb) ?_
  rw [one_div]
  simpa [a] using Local.padic_integer_inverse_le p (L := ℚ_[p]) ha

#print axioms receiveFiniteDyadic
end Q484.Mixed
