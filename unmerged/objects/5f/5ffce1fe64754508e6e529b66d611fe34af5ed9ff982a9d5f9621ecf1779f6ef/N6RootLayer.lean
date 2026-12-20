import Q484.HeightFull.N6Root
namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height.MarkedProjection Q484.FourierCut
open scoped Classical

theorem n6RootLayer {F B I A : Type} [AddCommGroup A] [Field F] [NumberField F]
    [AddCommGroup B] [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {N : ℕ} [NeZero N] (root₀ : ZMod N ≃+ killedBy N (Additive Fˣ))
    (β₀ : killedBy N B ≃+ ZMod N × ZMod N) (σ₀ : F →+* ℂ)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (expE : (ℂ × ℂ) →+ A) (ι : B →+ A) (hi : Function.Injective ι)
    (sur : Function.Surjective expE)
    (ker : ∀ x, expE x = 0 ↔ ∃ a : ℤ × ℤ, Ω (a.1,a.2) = x) :
    ∃ (root : ZMod N ≃+ killedBy N (Additive Fˣ)) (β' : killedBy N B ≃+ ZMod N × ZMod N),
      σ₀ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / (N:ℂ)) ∧
      (∀ v : ℤ × ℤ, ι (β'.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val =
        expE (Ω ((v.1:ℂ)/N,(v.2:ℂ)/N))) ∧
    ∃ r : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N),
      (∀ (σ : F →ₐ[ℚ] ℂ) (a : ZMod N), σ ((root a).val.toMul : F) =
        Complex.exp ((↑(r σ a).val : ℂ) * (2 * Real.pi * Complex.I / (N:ℂ)))) ∧
      ∀ (σ : F →ₐ[ℚ] ℂ) (β'' : killedBy N B ≃+ ZMod N × ZMod N)
        (w : Col I (PairIndex I) → ZMod N),
        let w' := chosenBasisChange β' β'' (r σ) w
        (∀ i, chosenGeneratorBase β'' w' i = chosenGeneratorBase β' w i) ∧
        ∀ j, σ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
          Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) *
            (2 * Real.pi * Complex.I / (N:ℂ))) := by
  obtain ⟨root,hr⟩ := chosenTowerRoot root₀ σ₀
  obtain ⟨β',hb⟩ := chosenTowerBasis β₀ Ω expE ι hi sur ker
  exact ⟨root, β', hr, hb, n6RootColumns (I := I) root β'⟩

#print axioms n6RootLayer
end Q484.HeightFull
