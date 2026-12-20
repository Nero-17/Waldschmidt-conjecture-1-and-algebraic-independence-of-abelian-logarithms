import Q484.HeightFull.Rank63Joint
import Q484.HeightFull.ChosenOrbitGeometry
namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

open Q484.HeightGrid.Direct
set_option maxHeartbeats 4000000 in
theorem rank63Batch.ofGeometry (row col : J → I)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (B : I → Fin 2 → ℂ) (γ : J → ℂ)
    (p : ℕ) [Fact p.Prime] (x : MarkParam I J → ℚ_[p])
    (hΩ : Ω.adjugate.det ≠ 0)
    (geometry : ∀ r : ℕ, 0 < r →
      let d := Fintype.card (MarkWord I J (2*r))
      let w := twistStoppedVector row col 1 Ω B γ 0
      ∃ b₀ : ℕ, 0 < b₀ ∧
        ∀ j : ℕ → ℕ, (∀ᶠ t in atTop, markStopped r d w (cutoff b₀ t) (level b₀ d t) (j t)) →
        let forms := fun t => stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) w)
          (cutoff b₀ t) (stageError d (level b₀ d t)) (j t)
        let pool := scaledPool b₀ j
        ∀ seq q : ℕ → ℕ, PaperScale seq (fun t => degree b₀ t (j t)) →
          (∀ t, NeZero (seq t ^ (2*r))) → (∀ t, q t ∣ seq t ^ (2*r)) →
          (∀ t, ∀ l : ↥(pool t), l.val ∣ seq t ^ (2*r)) →
          (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
            ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pureCoordinates (2*r) w)
              (forms t) (pool t) p (2*r) (stageSize d (level b₀ d t) (j t)) (q t)) →
          MarkStable row col 1 1 r w (cutoff b₀) j (level b₀ d) ∧
          ∀ (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ),
            ChosenOrbitSequence row col r f a p x seq) :
    rank63Batch row col x :=
  ⟨Ω,B,γ,hΩ,chosenOrbitGeometry row col Ω B γ p x hΩ geometry⟩

#print axioms rank63Batch.ofGeometry
end Q484.Height
