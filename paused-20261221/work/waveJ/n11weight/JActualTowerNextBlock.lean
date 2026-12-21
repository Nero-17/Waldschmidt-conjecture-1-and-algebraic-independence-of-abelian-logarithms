import JATowerFactorial
import JActualTowerNextIdeal
namespace Q484.Local
open Q484.Smooth Q484.OnePlaceFull
open scoped NumberField

theorem towerNextBlockClears {F : Type} [Field F] [NumberField F]
    (ρ : ℝ) (hρ : 8 ≤ ρ) (N : ℕ) (enough : ⌈ρ^60⌉₊ ≤ N)
    (B c J j : ℕ) (hj : j ≤ J) (g : Fin (N / ⌈ρ^60⌉₊))
    {G : Ideal (𝓞 F)} {y : F} {W : ℝ}
    (hy : IdealClears G y ∧ ∀ σ : F →ₐ[ℚ] ℂ, ‖σ y‖ ≤ W) :
    let d := (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g).factorial^c * 2^B * j.factorial
    let M := (2 * ⌈ρ^60⌉₊).factorial^c * 2^B * J.factorial
    IdealClears (G * Ideal.span ({(M : 𝓞 F)} : Set (𝓞 F))) (y / (d : F)) ∧
      ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (y / (d : F))‖ ≤ W := by
  exact towerNextDivided
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.factorial_ne_zero _))
      (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))) (Nat.factorial_ne_zero _))
    (mul_dvd_mul (towerBlockCommonFactorial ρ hρ N enough B c g)
      (Nat.factorial_dvd_factorial hj)) hy

theorem towerNextLocalModel {F K : Type} [Field F] [NumberField F]
    [NormedField K] (embed : F →+* K)
    (hint : ∀ z : 𝓞 F, ‖embed (algebraMap (𝓞 F) F z)‖ ≤ 1)
    {G : Ideal (𝓞 F)} {y : F} (hy : IdealClears G y)
    (a : 𝓞 F) (ha : a ∈ G) :
    ‖embed (algebraMap (𝓞 F) F a)‖ * ‖embed y‖ ≤ 1 := by
  obtain ⟨b, hb⟩ := hy a ha
  rw [← norm_mul, ← map_mul, hb]
  exact hint b

#print axioms towerNextBlockClears
#print axioms towerNextLocalModel
end Q484.Local
