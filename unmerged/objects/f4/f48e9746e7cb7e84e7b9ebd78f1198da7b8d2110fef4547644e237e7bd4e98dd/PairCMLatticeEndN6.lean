import Q484.JointCrystal.Entry75CMLattice22
import Q484.Crystal.ExceptionNeroFirstCMSquare
import Q484.Crystal.PairPhysicalEndN6
namespace Q484.Crystal.NeroFirstCopy
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

open Q484.JointCrystal Q484.MixedSlots WeierstrassCurve.Affine
set_option maxHeartbeats 1200000

theorem pairCMLatticeEndN6 {L F K : Type} [Field L] [Field K] [Algebra L ℂ] [Algebra L K]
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
    {k T : Type} [Field k] [Field T] [Algebra k T] [DecidableEq T] [Algebra T ℂ]
    {E : Fin 3 → WeierstrassCurve.Affine k} (d : ∀ i, CurveBetti (E i) T)
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])
    (i : Fin 3) (href : Ω₀ = threeShiftPeriods d hi i)
    (f : Point (((E i).baseChange T).baseChange ℂ) →+
      Point (((E i).baseChange T).baseChange ℂ))
    (hf : ∀ z, (d i).exp (ζ*z) = f ((d i).exp z))
    (hs : ∀ i, s i ≠ 0) (compat : ∀ z, σ (algebraMap L F z) = algebraMap L K z)
    (available : firstActualWindows w₀ δ Ω' Ω₀ A B σ s X) :
    actualSingleN6 w₀ X := by
  obtain ⟨R,_,hr⟩ := entry75CMLattice22 d hi i ζ hζ f hf
  let C := (1 + (2 : ℕ) • R).map (Int.castRingHom ℚ)
  have he : C.map (Rat.castHom ℂ) = (1 + (2 : ℕ) • R).map (Int.castRingHom ℂ) := by
    ext a b
    simp [C]
  have cm : !![1+2*ζ,0;0,-(1+2*ζ)] * Ω₀ = Ω₀ * C.map (Rat.castHom ℂ) := by
    rw [he,href]
    exact hr
  have hz : (1+2*ζ)^2 = -3 := by linear_combination 4 * hζ
  have hC := firstCMSquare Ω₀ C _ hz (hΩ₀.trans_ne hd) cm
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    δ, Ω, Ω', Ω₀, A, B, C, σ, s,
    hd, hΩ, ha, hb, period, hC, hΩ₀, ?_, hs, compat, available⟩
  rw [hw]
  exact cm

#print axioms pairCMLatticeEndN6
end Q484.Crystal.NeroFirstCopy

