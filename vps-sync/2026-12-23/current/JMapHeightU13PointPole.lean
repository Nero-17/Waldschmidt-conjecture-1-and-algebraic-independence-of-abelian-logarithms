import Q484.Height.BernardiSquare
namespace Q484.Height
open WeierstrassCurve
theorem u13_point_pole (W : WeierstrassCurve.Affine ℚ) {x y : ℚ}
    (P : W.Equation x y)
    (h₁ : ∀ (p : ℕ) [Fact p.Prime], 0 ≤ bernardiVal p W.a₁)
    (h₂ : ∀ (p : ℕ) [Fact p.Prime], 0 ≤ bernardiVal p W.a₂)
    (h₃ : ∀ (p : ℕ) [Fact p.Prime], 0 ≤ bernardiVal p W.a₃)
    (h₄ : ∀ (p : ℕ) [Fact p.Prime], 0 ≤ bernardiVal p W.a₄)
    (h₆ : ∀ (p : ℕ) [Fact p.Prime], 0 ≤ bernardiVal p W.a₆) 
    (p : ℕ) [Fact p.Prime] (reduction : p ∣ x.den) :
    ∃ d : ℕ, 0 < d ∧ x.den = d^2 ∧ p ∣ d ∧
      padicValRat p x = -2 * padicValRat p (d : ℚ) ∧ padicValRat p x < 0 := by
  obtain ⟨d,hd,hden⟩ := bernardi_square_of_integral W P h₁ h₂ h₃ h₄ h₆
  have prime : p.Prime := Fact.out
  rw [hden] at reduction
  have dv := prime.dvd_of_dvd_pow reduction
  have pos : 0 < multiplicity p d := multiplicity_pos_of_dvd dv
    (Nat.finiteMultiplicity_iff.mpr ⟨prime.ne_one, hd⟩)
  have h := Rat.num_or_den_zero_padicVal x prime
  rw [hden, Nat.multiplicity_pow] at h
  refine ⟨d,hd,hden,dv,?_⟩
  rw [padicValRat_def, hden, Nat.multiplicity_pow, padicValRat.of_nat]
  omega
end Q484.Height
