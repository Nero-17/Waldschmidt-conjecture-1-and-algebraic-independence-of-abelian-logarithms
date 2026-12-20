import Q484.HeightFull.ChosenSample

namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

set_option maxHeartbeats 1600000 in
theorem chosenStage (row col : J → I)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (B : I → Fin 2 → ℂ) (γ : J → ℂ)
    (p : ℕ) [Fact p.Prime] (x : MarkParam I J → ℚ_[p])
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
            let W := fun l => markedStage r w (cutoff b₀ l) (stageError d (level b₀ d l)) (j l)
            let scale := fun l => stageSize d (level b₀ d l) (j l)
            MarkStable row col 1 1 r w (cutoff b₀) j (level b₀ d) ∧
            ∃ (seq q : ℕ → ℕ) (forms : ℕ → Set ((Fin (2*r) → Col I J) → ℤ))
              (pool : ℕ → Finset ℕ) (u v : ℕ),
              (∀ᶠ l in atTop, seq l = sampledIndex (forms l) (pool l) (q l) ∧
                ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pureCoordinates (2*r) w)
                  (forms l) (pool l) p (2*r) (scale l) (q l)) ∧
              ∀ᶠ l in atTop, ∃ t b : ℕ, t ≤ seq l ^ u ∧ b ≤ seq l ^ v ∧
                ReceivingBatch row col r f a p x U (W l) Φ (((2:ℝ)^((seq l)^4))⁻¹) t b) :
    ChosenBatches row col 1 1 Ω.adjugate (fun i => (twistV Ω B i 0, twistV Ω B i 1)) (-γ) p x := by
  intro f hf hz a ha r hr c Φ read d w
  obtain ⟨b,hb,j,growth,prev,stable,seq,q,forms,pool,u,v,sample,receive⟩ :=
    run f hf hz a ha r hr c read
  have eq : w = twistStoppedVector row col 1 Ω B γ 0 := by
    simp only [w,twistStoppedVector,Int.cast_one,add_zero]
  rw [eq]
  refine ⟨b,hb,j,growth,prev,stable,?_⟩
  exact chosenSample growth sample (fun l m t b' =>
    ReceivingBatch row col r f a p x Ω.adjugate
      (markedStage r (twistStoppedVector row col 1 Ω B γ 0) (cutoff b l)
        (stageError d (level b d l)) (j l)) Φ (((2:ℝ)^(m^4))⁻¹) t b') (u:=u) (v:=v) receive

#print axioms chosenStage
end Q484.Height
