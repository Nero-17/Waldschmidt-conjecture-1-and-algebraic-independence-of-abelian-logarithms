import Q484.HeightDisk.ModelFrame
namespace Q484.Height
open Q484.HeightDisk
variable {L : Type} [NormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]

theorem rankArchTorusPeriodBounds (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (E : WeierstrassCurve L)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (_h6 : ‖E.a₆‖ ≤ 1)
    (g₂ : L) (hg₂ : g₂ = E.c₄/12) : ‖g₂ / 2‖ ≤ ((p:ℝ)^3)^3 := by
  obtain ⟨hb₂,hb₄⟩ := long_b_integral E h1 h2 h3 h4
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  refine (norm_g₂_long p E.b₂ E.b₄ g₂ hb₂ hb₄ ?_).trans ?_
  · rw [hg₂,WeierstrassCurve.c₄]
    ring
  · rw [← pow_mul]
    exact pow_le_pow_right₀ hp1 (by decide)

#print axioms rankArchTorusPeriodBounds
end Q484.Height
