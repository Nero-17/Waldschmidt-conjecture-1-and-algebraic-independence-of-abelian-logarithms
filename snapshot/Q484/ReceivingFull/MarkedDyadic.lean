import Q484.QuantFull.DyadicTowerHeight
import Q484.Division.ReceivePadic

namespace Q484.ReceivingFull
open Q484.Division Q484.QuantTheta NumberField IsDedekindDomain MvPolynomial
set_option maxHeartbeats 1500000

theorem marked_two (p : ℕ) [Fact p.Prime] (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L] :
    1 ≤ ‖(2:L)‖ * 2 := by
  have h : ‖((2:ℕ) : L)‖ = ‖((2:ℕ) : ℚ_[p])‖ := by
    simpa only [map_natCast] using norm_algebraMap' L ((2:ℕ) : ℚ_[p])
  by_cases hp : p ∣ 2
  · have h₁ := (Fact.out : p.Prime).two_le
    have h₂ := Nat.le_of_dvd (by decide : 0 < 2) hp
    have he : p = 2 := le_antisymm h₂ h₁
    subst p
    rw [Padic.norm_p] at h
    norm_num at h
    rw [h]
    norm_num
  · rw [Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp)] at h
    norm_num at h
    rw [h]
    norm_num

theorem marked_dyadic_bound (p : ℕ) [Fact p.Prime]
    {F L : Type} [Field F] [NormedField L] [NormedAlgebra ℚ_[p] L] [IsUltrametricDist L]
    (embed : F →+* L) {im z : F} (him : im^2 = -1) (bits : ℕ)
    (hz : ∃ a b : ℤ, (2:F)^bits * z = (a:F) + (b:F) * im) :
    ‖embed z‖ ≤ (2:ℝ)^bits := by
  obtain ⟨a,b,hab⟩ := hz
  have hi : ‖embed im‖ ≤ 1 := by
    have h : ‖embed im‖^2 = 1 := by rw [← norm_pow, ← map_pow, him, map_neg, map_one, norm_neg, norm_one]
    nlinarith
  have h₁ : ‖(2:L)‖^bits * ‖embed z‖ ≤ 1 := by
    have htwo : embed (2:F) = (2:L) := by
      simpa only [Nat.cast_ofNat] using map_natCast embed 2
    rw [← norm_pow, ← norm_mul, ← htwo, ← map_pow, ← map_mul, hab, map_add,
      map_mul, map_intCast, map_intCast]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (IsUltrametricDist.norm_intCast_le_one _ _) ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hi).trans
      (IsUltrametricDist.norm_intCast_le_one _ _)
  have h₂ := one_le_pow₀ (marked_two p L) (n:=bits)
  rw [mul_pow] at h₂
  calc
    ‖embed z‖ ≤ ‖embed z‖ * (‖(2:L)‖^bits * (2:ℝ)^bits) := le_mul_of_one_le_right (norm_nonneg _) h₂
    _ = (‖(2:L)‖^bits * ‖embed z‖) * (2:ℝ)^bits := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) h₁

theorem marked_dyadic {K F U V : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K))
    [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ₀ : F →ₐ[ℚ] ℂ) {im : F} (him : σ₀ im = Complex.I)
    (q : U → MvPolynomial V F) (bits : ℕ)
    (hq : ∀ u m, ∃ a b : ℤ, (2:F)^bits * (q u).coeff m = (a:F) + (b:F) * im) :
    ∀ v u m, ‖algebraMap F (receiveField F p place v) ((q u).coeff m)‖ ≤ (2:ℝ)^bits :=
  fun _ u m => marked_dyadic_bound p _ (dyadicTowerI σ₀ him) bits (hq u m)

#print axioms marked_dyadic
end Q484.ReceivingFull
