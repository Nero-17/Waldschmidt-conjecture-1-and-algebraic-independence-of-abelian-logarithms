import Q484.HeightFull.ChosenOrbitGeometry
import Q484.HeightFull.StoppedUpper
namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

open Q484.HeightGrid.Direct
set_option maxHeartbeats 4000000 in
def directionSampled82 (row col : J → I)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (B : I → Fin 2 → ℂ) (γ : J → ℂ)
    (p : ℕ) [Fact p.Prime] (x : MarkParam I J → ℚ_[p])
    : Prop :=
    ∀ r : ℕ, 0 < r →
      let d := Fintype.card (MarkWord I J (2*r))
      let w := twistStoppedVector row col 1 Ω B γ 0
      ∃ b₀ : ℕ, 0 < b₀ ∧
        ∀ j : ℕ → ℕ, (∀ᶠ t in atTop, markStopped r d w (cutoff b₀ t) (level b₀ d t) (j t)) →

        let forms := fun t => stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) w)
          (cutoff b₀ t) (stageError d (level b₀ d t)) (j t)
        let pool := scaledPool b₀ j
        ∃ seq q : ℕ → ℕ, PaperScale seq (fun t => degree b₀ t (j t)) ∧
          (∀ t, NeZero (seq t ^ (2*r))) ∧ (∀ t, q t ∣ seq t ^ (2*r)) ∧
          (∀ t, ∀ l : ↥(pool t), l.val ∣ seq t ^ (2*r)) ∧
          (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
            ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pureCoordinates (2*r) w)
              (forms t) (pool t) p (2*r) (stageSize d (level b₀ d t) (j t)) (q t)) ∧
          StoppedOrbit row col 1 1 r w (cutoff b₀) j (level b₀ d) ∧

          ∀ (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ),
            ChosenOrbitSequence row col r f a p x seq
set_option maxHeartbeats 4000000 in
theorem directionBatches82_of_sampled (row col : J → I)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (B : I → Fin 2 → ℂ) (γ : J → ℂ)
    (p : ℕ) [Fact p.Prime] (x : MarkParam I J → ℚ_[p])
    (hΩ : Ω.adjugate.det ≠ 0) (tower : directionSampled82 row col Ω B γ p x) :
    ChosenBatches row col 1 1 Ω.adjugate (fun i => (twistV Ω B i 0, twistV Ω B i 1)) (-γ) p x := by
  by_cases h : Nonempty (MarkParam I J)
  · letI := h
    apply chosenOrbitStage row col Ω B γ p x hΩ
    intro U f hf hz a ha r hr c Φ read d w
    obtain ⟨b₀,hb,produce⟩ := tower r hr
    have hw : w .scalar ≠ 0 := by
      simpa only [w,twistStoppedVector,markNormalized] using hΩ
    obtain ⟨j,growth,prev,stop⟩ := chosenStageStop r d rfl w hw b₀ hb
    obtain ⟨seq,q,_,_,_,_,sample,orbit,data⟩ := produce j stop
    exact ⟨b₀,hb,j,growth,prev,orbit.stable one_ne_zero,seq,q,_,_,sample,data f a⟩
  · exact chosenEmpty h

#print axioms directionBatches82_of_sampled
end Q484.Height

