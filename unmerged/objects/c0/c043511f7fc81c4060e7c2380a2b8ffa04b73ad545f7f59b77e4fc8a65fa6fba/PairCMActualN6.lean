import Q484.Crystal.PairCMActionN6
import Q484.Crystal.PairPhysicalEndN6
namespace Q484.Crystal.NeroFirstCopy
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

theorem pairCMActualN6 {L F K : Type} [Field L] [Field K] [Algebra L ℂ] [Algebra L K]
    [Field F] [NumberField F] [Algebra F ℂ] [Algebra L F] [IsScalarTower L F ℂ]
    (w₀ : L) (X : Fin 1 → NeroSL K)
    (δ : ℂ) (Ω : Fin 1 → M₂) (Ω' : Fin 1 × Fin 4 → M₂) (Ω₀ : M₂)
    (A : Fin 1 × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : Fin 1 × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (σ : F →+* K) (s : Fin 1 → K)
    (hd : δ ≠ 0) (hΩ : ∀ i, (Ω i).det = δ)
    (ha : ∀ l, (A l).det = 1) (hb : ∀ l, (B l).det = 1)
    (period : ∀ l, (A l).map (algebraMap F ℂ) * Ω l.1 = Ω' l * (B l).map (Rat.castHom ℂ))
    (hΩ₀ : Ω₀.det = δ) (ζ : ℂ) (hζ : ζ^2 + ζ + 1 = 0)
    (hw : algebraMap L ℂ w₀ = 1 + 2*ζ)
    (lattice : ∀ j, ∃ a b : ℤ,
      Ω₀ 0 0 * a + Ω₀ 0 1 * b = ζ * Ω₀ 0 j ∧
      Ω₀ 1 0 * a + Ω₀ 1 1 * b = ζ^2 * Ω₀ 1 j)
    (hs : ∀ i, s i ≠ 0) (compat : ∀ z, σ (algebraMap L F z) = algebraMap L K z)
    (available : firstActualWindows w₀ δ Ω' Ω₀ A B σ s X) :
    actualSingleN6 w₀ X := by
  obtain ⟨R,hC,cm⟩ := pairCMActionN6 Ω₀ (hΩ₀.trans_ne hd) ζ hζ lattice
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    δ, Ω, Ω', Ω₀, A, B, 1 + (2 : ℚ) • R.map (Int.castRingHom ℚ), σ, s,
    hd, hΩ, ha, hb, period, hC, hΩ₀, ?_, hs, compat, available⟩
  rw [hw]
  exact cm

#print axioms pairCMActualN6
end Q484.Crystal.NeroFirstCopy
