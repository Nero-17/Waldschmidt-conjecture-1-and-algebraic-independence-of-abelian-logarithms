import JYShiftRates
import JYShiftCeil
open Filter
namespace Q484.Main
theorem jy_shift_rates_ceil (a b ε : ℝ) (he : 0 < ε) :
    ∃ c : ℕ, ∀ (Rs : ℕ → ℝ) (A₀ : ℝ) (g n C H : ℕ) (J : ℝ), 0 ≤ J →
      40 < A₀ → (∀ᶠ N in atTop, 1 ≤ Rs N) → (∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, Rs N ≤ (N : ℝ) ^ δ) →
      ∀ᶠ N : ℕ in atTop,
        (3 : ℝ) ≤ N ∧
        6 * ((n+1 : ℕ) : ℝ) * C * (⌈Rs N ^ (2 * A₀ + 5)⌉₊ : ℝ) ^ (g+1) < (N : ℝ)^2 ∧
        6 * (⌈Rs N ^ (2 * A₀ + 5)⌉₊ : ℝ)^2 < (N : ℝ)^2 ∧
        (⌈Rs N ^ (2 * A₀ + 5)⌉₊ : ℝ)*H ≤ (N : ℝ) ∧ (⌈Rs N ^ (2 * A₀ + 5)⌉₊ : ℝ)*J ≤ (N : ℝ)^(ε/2) ∧
        a+1 < 1*(c:ℝ) ∧ b+1 < ε/2*(c:ℝ) := by
  obtain ⟨c, hc⟩ := jy_shift_rates a b ε he
  refine ⟨c, ?_⟩
  intro Rs A₀ g n C H J hJ ha hone hR
  exact hc (fun N => ⌈Rs N ^ (2 * A₀ + 5)⌉₊) g n C H J hJ (shiftL_subpower Rs A₀ ha hone hR)

theorem jy_shift_total_ceil (a b ε : ℝ) (he : 0 < ε) :
    ∃ c : ℕ, ∀ (Rs : ℕ → ℝ) (A₀ : ℝ) (g n C H : ℕ) (J : ℝ), 0 ≤ J →
      40 < A₀ → (∀ᶠ N in atTop, 1 ≤ Rs N) → (∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, Rs N ≤ (N : ℝ) ^ δ) →
      ∀ᶠ N : ℕ in atTop, ∀ (M P G : ℕ), 0 < G →
        M * N ^ 2 ≤ H * G → (P:ℝ) / G ≤ J * (N:ℝ) ^ (-ε) →
        (N:ℝ)^a * ((⌈Rs N ^ (2 * A₀ + 5)⌉₊:ℝ)*M/G)^c + (N:ℝ)^b * ((⌈Rs N ^ (2 * A₀ + 5)⌉₊:ℝ)*P/G)^c +
        (((n+1 : ℕ) : ℝ) * C * (⌈Rs N ^ (2 * A₀ + 5)⌉₊:ℝ)^(g+1) + (⌈Rs N ^ (2 * A₀ + 5)⌉₊:ℝ)^2) / (N:ℝ)^2 < 1 := by
  obtain ⟨c, hc⟩ := jy_shift_total a b ε he
  refine ⟨c, ?_⟩
  intro Rs A₀ g n C H J hJ ha hone hR
  exact hc (fun N => ⌈Rs N ^ (2 * A₀ + 5)⌉₊) g n C H J hJ (shiftL_subpower Rs A₀ ha hone hR)

end Q484.Main
#print axioms Q484.Main.jy_shift_total_ceil
