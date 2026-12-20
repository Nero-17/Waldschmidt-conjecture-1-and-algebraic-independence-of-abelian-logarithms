import Q484.HeightFull.ChosenGridMass
import Q484.HeightFull.N6RootLayer
namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height.MarkedProjection Q484.FourierCut
open scoped Classical
open Q484.Criterion Q484.Readout Q484.Stopping MvPolynomial

theorem n6SampleLayer {F B I A : Type} [AddCommGroup A] [Field F] [NumberField F]
    [AddCommGroup B] [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {N : ℕ} [NeZero N] (root₀ : ZMod N ≃+ killedBy N (Additive Fˣ))
    (β₀ : killedBy N B ≃+ ZMod N × ZMod N) (σ₀ : F →+* ℂ)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (expE : (ℂ × ℂ) →+ A) (ι : B →+ A) (hi : Function.Injective ι)
    (sur : Function.Surjective expE)
    (ker : ∀ x, expE x = 0 ↔ ∃ a : ℤ × ℤ, Ω (a.1,a.2) = x) 
    {V W X T : Type} [Fintype V] [Fintype X] {D : ℕ} {H : ℝ}
    (letters : W → T → Matrix X X (MvPolynomial V F))
    (deg : ∀ v q x y, (letters v q x y).totalDegree ≤ D)
    (bound : W → (F →ₐ[ℚ] ℂ) → T → X → X → ℝ)
    (pos : ∀ v σ q x y, 0 ≤ bound v σ q x y)
    (cost : ∀ v σ q x, gridMassFactor V D * (∑ y, bound v σ q x y) ≤ (2:ℝ)^H)
    (sample : ∀ v (σ : F →ₐ[ℚ] ℂ) q x y (a : V → Fin (D+1)),
      ‖σ (eval (fun i => gridNode F (a i)) (letters v q x y))‖ ≤ bound v σ q x y) :
    (∀ v (σ : F →ₐ[ℚ] ℂ) q x, ∑ y, nodeMass σ 1 (letters v q x y) ≤ (2:ℝ)^H) ∧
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
  refine ⟨?_, n6RootLayer (I := I) root₀ β₀ σ₀ Ω expE ι hi sur ker⟩
  intro v σ q x
  have h := cost v σ q x
  rw [Finset.mul_sum] at h
  exact le_trans (Finset.sum_le_sum (fun y _ =>
    gridMass_bound σ _ (deg v q x y) (pos v σ q x y) (sample v σ q x y))) h

#print axioms n6SampleLayer
end Q484.HeightFull
