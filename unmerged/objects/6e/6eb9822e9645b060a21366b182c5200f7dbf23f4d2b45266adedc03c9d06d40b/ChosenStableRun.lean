import Q484.HeightFull.ChosenStage
import Q484.HeightFull.StoppedUpper
namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem chosenStableRun (row col : J → I)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (B : I → Fin 2 → ℂ) (γ : J → ℂ)
    (p : ℕ) [Fact p.Prime] (x : MarkParam I J → ℚ_[p])
    (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (Φ : MarkPower I J r →L[ℂ] ℂ) (b : ℕ) (hb : 0 < b)
    (j seq q : ℕ → ℕ) (forms : ℕ → Set ((Fin (2*r) → Col I J) → ℤ))
    (pool : ℕ → Finset ℕ) (u v : ℕ) :
    let U := Ω.adjugate
    let d := Fintype.card (MarkWord I J (2*r))
    let w := twistStoppedVector row col 1 Ω B γ 0
    let W := fun l => markedStage r w (cutoff b l) (stageError d (level b d l)) (j l)
    let scale := fun l => stageSize d (level b d l) (j l)
    Tendsto scale atTop atTop →
    (∀ᶠ l in atTop, ∀ i < j l,
      cutoff b l i ≤ ((2^((scale l)^4) : ℕ) : ℤ) ∧
      stageError d (level b d l) i ≤ ((2:ℝ)^(2*(scale l)^5))⁻¹) →
    (∀ᶠ l in atTop, seq l = sampledIndex (forms l) (pool l) (q l) ∧
      ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pureCoordinates (2*r) w)
        (forms l) (pool l) p (2*r) (scale l) (q l)) →
    ∀ {model : ℕ → Prop},
    ((∀ᶠ l in atTop, model l) → MarkStable row col 1 1 r w (cutoff b) j (level b d)) →
    (∀ᶠ l in atTop, model l ∧ ∃ t z : ℕ, t ≤ seq l ^ u ∧ z ≤ seq l ^ v ∧
        ReceivingBatch row col r f a p x U (W l) Φ (((2:ℝ)^((seq l)^4))⁻¹) t z) →
          ∃ b₀ : ℕ, 0 < b₀ ∧
          ∃ j : ℕ → ℕ, Tendsto (fun l => stageSize d (level b₀ d l) (j l)) atTop atTop ∧
            (∀ᶠ l in atTop, ∀ i < j l,
              cutoff b₀ l i ≤ ((2^((stageSize d (level b₀ d l) (j l))^4) : ℕ) : ℤ) ∧
              stageError d (level b₀ d l) i ≤ ((2:ℝ)^(2*(stageSize d (level b₀ d l) (j l))^5))⁻¹) ∧
            let W := fun l => markedStage r w (cutoff b₀ l) (stageError d (level b₀ d l)) (j l)
            let scale := fun l => stageSize d (level b₀ d l) (j l)
            MarkStable row col 1 1 r w (cutoff b₀) j (level b₀ d) ∧
            ∃ (seq q : ℕ → ℕ) (forms : ℕ → Set ((Fin (2*r) → Col I J) → ℤ))
              (pool : ℕ → Finset ℕ) (u v : ℕ),
              (∀ᶠ l in atTop, seq l = sampledIndex (forms l) (pool l) (q l) ∧
                ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pureCoordinates (2*r) w)
                  (forms l) (pool l) p (2*r) (scale l) (q l)) ∧
              ∀ᶠ l in atTop, ∃ t b : ℕ, t ≤ seq l ^ u ∧ b ≤ seq l ^ v ∧
                ReceivingBatch row col r f a p x U (W l) Φ (((2:ℝ)^((seq l)^4))⁻¹) t b := by
  intro U d w W scale growth prev sample model stable both
  exact ⟨b,hb,j,growth,prev,stable (both.mono fun _ h => h.1),seq,q,forms,pool,u,v,sample,
    both.mono fun _ h => h.2⟩

theorem chosenTwistStable (row col : J → I)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (B : I → Fin 2 → ℂ) (γ : J → ℂ)
    (r b : ℕ) (j : ℕ → ℕ) :
    let d := Fintype.card (MarkWord I J (2*r))
    let w := twistStoppedVector row col 1 Ω B γ 0
    StoppedOrbit row col 1 1 r w (cutoff b) j (level b d) →
    MarkStable row col 1 1 r w (cutoff b) j (level b d) := by
  intro d w orbit
  exact orbit.stable one_ne_zero

#print axioms chosenStableRun
#print axioms chosenTwistStable
end Q484.Height

