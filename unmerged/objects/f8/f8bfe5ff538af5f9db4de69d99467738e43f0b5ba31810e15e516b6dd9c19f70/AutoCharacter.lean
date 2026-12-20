import Q484.MixedFull.Character

namespace Q484.CompareFull

/-- The primitive root already determines a separating multiplicative
character family. The register order uses the same product as RawArbitraryGrid. -/
theorem autoCharacter (k b d : ℕ) {N : ℕ} [NeZero N]
    {K : Type} [Field K] [NumberField K]
    (σ₀ : K →ₐ[ℚ] ℂ) (ζ : K)
    (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1) :
    let G := Multiplicative (Fin d → ZMod N)
    ∃ char : G → G →* Kˣ, Function.Injective char ∧
      (∀ a c, char (a*c) = char a * char c) ∧
      (∀ x y, (char x y : K) = ζ ^ (dotProduct x.toAdd y.toAdd).val) ∧
      Nonempty (Fin (k*(b*d)) ≃ Fin k × Fin b × Fin d) := by
  obtain ⟨χ, hinj, hmul, hval⟩ :=
    Q484.Mixed.divisionCharacter d σ₀.toRingHom ζ hζ hroot
  refine ⟨χ, hinj, hmul, hval, ⟨(Fintype.equivFinOfCardEq ?_).symm⟩⟩
  simp only [Fintype.card_prod, Fintype.card_fin]

end Q484.CompareFull
