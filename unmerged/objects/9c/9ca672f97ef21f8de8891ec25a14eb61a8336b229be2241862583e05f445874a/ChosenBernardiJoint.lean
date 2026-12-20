import Q484.HeightFull.ChosenStage
import Q484.HeightFull.MarkProject
import Q484.SignedDirection.ChosenData

namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial
open scoped Classical
variable {I : Type} [Fintype I] [LinearOrder I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
set_option maxHeartbeats 3000000 in
theorem chosenBernardiJoint {G : Type*} [AddCommGroup G]
    (p : ℕ) [Fact p.Prime] (g : ℚ_[p]ˣ →* Multiplicative ℚ_[p]) (S : ℚ_[p] → ℚ_[p])
    (X₀ : G → ℚ) (q : G →+ ℚ_[p]) (P : I → G) (m : ℕ) (chi s : I → ℚ_[p])
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (hΩ : Ω.det = twistTau)
    (B : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ) :
    let row := fun j : PairIndex I => j.val.1
    let col := fun j : PairIndex I => j.val.2
    let x := bernardiGridFrame g S X₀ q P m chi s
    let t := fun i => chi i - 1 / s i
    (let U := Ω.adjugate
      ∀ f : MvPolynomial (MarkIndex I (PairIndex I)) ℚ, f ≠ 0 → aeval (projectMarks x) f = 0 →
        ∀ a : MarkIndex I (PairIndex I) → ℤ, aeval (fun i => (a i : ℂ)) f ≠ 0 →
        ∀ (r : ℕ), 0 < r → ∀ (c : (Fin (2*r) → Col I (PairIndex I)) → ℚ),
          let Φ := continuousRationalFunctional ℂ c
          (∀ y, Φ (markedSample r U y) = U.det ^ r * aeval y f) →
          let d := Fintype.card (MarkWord I (PairIndex I) (2*r))
          let w := twistStoppedVector row col 1 Ω B γ 0
          ∃ b₀ : ℕ, 0 < b₀ ∧
          ∃ j : ℕ → ℕ, Tendsto (fun l => stageSize d (level b₀ d l) (j l)) atTop atTop ∧
            (∀ᶠ l in atTop, ∀ i < j l,
              cutoff b₀ l i ≤ ((2^((stageSize d (level b₀ d l) (j l))^4) : ℕ) : ℤ) ∧
              stageError d (level b₀ d l) i ≤ ((2:ℝ)^(2*(stageSize d (level b₀ d l) (j l))^5))⁻¹) ∧
            let W := fun l => markedStage r w (cutoff b₀ l) (stageError d (level b₀ d l)) (j l)
            let scale := fun l => stageSize d (level b₀ d l) (j l)
            MarkStable row col 1 1 r w (cutoff b₀) j (level b₀ d) ∧
            ∃ (seq q : ℕ → ℕ) (forms : ℕ → Set ((Fin (2*r) → Col I (PairIndex I)) → ℤ))
              (pool : ℕ → Finset ℕ) (u v : ℕ),
              (∀ᶠ l in atTop, seq l = sampledIndex (forms l) (pool l) (q l) ∧
                ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I (PairIndex I))) (pureCoordinates (2*r) w)
                  (forms l) (pool l) p (2*r) (scale l) (q l)) ∧
              ∀ᶠ l in atTop, ∃ t b : ℕ, t ≤ seq l ^ u ∧ b ≤ seq l ^ v ∧
                ReceivingBatch row col r f a p x U (W l) Φ (((2:ℝ)^((seq l)^4))⁻¹) t b) →
    HasMarkedGrids Ω.adjugate (projectMarks x) ∧
    ∀ {T F : Type} [Field T] [CharZero T] [Field F] [CharZero F]
        [Algebra F T] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F T] (emb : ℚ_[p] →ₐ[ℚ] T),
      AlgebraicIndependent F (emb ∘ Sum.elim (fun i : I × Fin 2 =>
        if i.2 = 0 then (m : ℚ_[p]) * q (P i.1) else t i.1)
        (bernardiGridMark (bernardiUpperLog g) X₀ (S ∘ q) q P m t)) := by
  intro row col x t run
  have hU : Ω.adjugate.det ≠ 0 := by
    rw [twist_det Ω hΩ,twistTau]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have batch := chosenStage row col Ω B γ p x run
  have grid := batch.grids one_ne_zero hU
  refine ⟨grid,?_⟩
  intro T F _ _ _ _ _ _ _ emb
  have marked := marked_independent_of_grids ℚ Ω.adjugate _ grid
  unfold x at marked
  rw [(project_bernardiGridFrame g S X₀ q P m chi s).1] at marked
  exact (marked.map' (f := emb) emb.injective).extendScalars F

#print axioms chosenBernardiJoint
end Q484.Height
