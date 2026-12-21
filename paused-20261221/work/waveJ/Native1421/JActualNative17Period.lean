import JActualFifth1721
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
namespace Q484.Native1421

theorem native17PeriodEntries {ι S Node Emb Base : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing S]
    (res : Emb → Base) (M : Node → Emb → Matrix ι ι ℂ)
    (D Ω : Base → Matrix ι ι ℂ) (K : Node → Matrix ι ι ℂ)
    (hM : ∀ a ρ i j, ∑ k, K a i k * M a ρ k j = Ω (res ρ) i j)
    (hD : ∀ b i j, ∑ k, D b i k * Ω b k j =
      if i = j then (2 * Real.pi * Complex.I : ℂ) else 0)
    (σ : ℂ →+* S) :
    ∀ a ρ, σ (2 * Real.pi * Complex.I : ℂ) • ((M a ρ).map σ)⁻¹ =
      (D (res ρ)).map σ * (K a).map σ := by
  refine fifth17PeriodProduct (2 * Real.pi * Complex.I : ℂ) res M D Ω K ?_ ?_ ?_ σ
  · apply isUnit_iff_ne_zero.mpr
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  · intro a ρ
    ext i j
    rw [Matrix.mul_apply, hM]
  · intro b
    ext i j
    rw [Matrix.mul_apply, hD, Matrix.smul_apply, Matrix.one_apply]
    split <;> simp

#print axioms native17PeriodEntries
end Q484.Native1421
