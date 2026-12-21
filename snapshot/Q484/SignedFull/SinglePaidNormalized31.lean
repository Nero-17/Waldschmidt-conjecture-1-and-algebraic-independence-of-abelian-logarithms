import Q484.HeightFull.ChosenJointChar
namespace Q484.Height

theorem singlePaidNormalized31 (d : ℕ) {F : Type} [Field F] [NumberField F] {N : ℕ} [NeZero N]
    (root : ZMod N ≃+ killedBy N (Additive Fˣ)) :
    let G := Multiplicative (Fin d → ZMod N)
    ∃ (ζ : (F →ₐ[ℚ] ℂ) → F) (χ : (F →ₐ[ℚ] ℂ) → G → G →* Fˣ),
      ∀ σ : F →ₐ[ℚ] ℂ, σ (ζ σ) = ZMod.stdAddChar (1 : ZMod N) ∧
        ζ σ ^ N = 1 ∧ Function.Injective (χ σ) ∧
        ∀ x y, (χ σ x y : F) = ζ σ ^ (dotProduct x.toAdd y.toAdd).val := by
  intro G
  choose ζ χ h using fun σ : F →ₐ[ℚ] ℂ => chosenJointChar d σ root
  exact ⟨ζ,χ,h⟩
#print axioms singlePaidNormalized31
end Q484.Height
