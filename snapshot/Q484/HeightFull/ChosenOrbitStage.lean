import Q484.HeightFull.ChosenOrbitResidual
import Q484.HeightFull.ChosenOrbitSequence
namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

open Q484.HeightGrid.Direct
set_option maxHeartbeats 4000000 in
theorem chosenOrbitStage [Nonempty (MarkParam I J)] (row col : J → I)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (B : I → Fin 2 → ℂ) (γ : J → ℂ)
    (p : ℕ) [Fact p.Prime] (x : MarkParam I J → ℚ_[p])
    (hΩ : Ω.adjugate.det ≠ 0)
    (run : let U := Ω.adjugate
      ∀ f : MvPolynomial (MarkIndex I J) ℚ, f ≠ 0 → aeval (projectMarks x) f = 0 →
        ∀ a : MarkIndex I J → ℤ, aeval (fun i => (a i : ℂ)) f ≠ 0 →
        ∀ (r : ℕ), 0 < r → ∀ (c : (Fin (2*r) → Col I J) → ℚ),
          let Φ := continuousRationalFunctional ℂ c
          (∀ y, Φ (markedSample r U y) = U.det ^ r * aeval y f) →
          let d := Fintype.card (MarkWord I J (2*r))
          let w := twistStoppedVector row col 1 Ω B γ 0
          ∃ b₀ : ℕ, 0 < b₀ ∧
          ∃ j : ℕ → ℕ, Tendsto (fun l => stageSize d (level b₀ d l) (j l)) atTop atTop ∧
            (∀ᶠ l in atTop, ∀ i < j l,
              cutoff b₀ l i ≤ ((2^((stageSize d (level b₀ d l) (j l))^4) : ℕ) : ℤ) ∧
              stageError d (level b₀ d l) i ≤ ((2:ℝ)^(2*(stageSize d (level b₀ d l) (j l))^5))⁻¹) ∧
            let scale := fun l => stageSize d (level b₀ d l) (j l)
            MarkStable row col 1 1 r w (cutoff b₀) j (level b₀ d) ∧
            ∃ (seq q : ℕ → ℕ) (forms : ℕ → Set ((Fin (2*r) → Col I J) → ℤ))
              (pool : ℕ → Finset ℕ),
              (∀ᶠ l in atTop, seq l = sampledIndex (forms l) (pool l) (q l) ∧
                ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pureCoordinates (2*r) w)
                  (forms l) (pool l) p (2*r) (scale l) (q l)) ∧
              ChosenOrbitSequence row col r f a p x seq) :
    ChosenBatches row col 1 1 Ω.adjugate (fun i => (twistV Ω B i 0, twistV Ω B i 1)) (-γ) p x := by
  apply chosenStage row col Ω B γ p x
  intro U f hf hz a ha r hr c Φ read d w
  obtain ⟨b₀,hb₀,j,growth,prev,stable,seq,q,forms,pool,sample,orbit⟩ := run f hf hz a ha r hr c read
  cases orbit with
  | @mk Δ scale k d₀ hk hd hpositive initial hinitial eF eD BF cW cM α b hα he hb cA E hbA hcE hwE
      Base _ _ place _ _ _ α₁ hα₁ L _ _ _ data =>
    refine ⟨b₀,hb₀,j,growth,prev,stable,seq,q,forms,pool,1,eD,sample,?_⟩
    apply chosenOrbitResidual row col r f a scale hk hd hpositive initial hinitial eF eD BF cW cM
      hα he hb cA E hbA hcE hwE p place hα₁ (L:=L) x Ω B γ hΩ ha Φ read b₀ j data growth prev stable
    filter_upwards [sample] with l hs
    rw [hs.1]
    exact ⟨hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩

#print axioms chosenOrbitStage
end Q484.Height

