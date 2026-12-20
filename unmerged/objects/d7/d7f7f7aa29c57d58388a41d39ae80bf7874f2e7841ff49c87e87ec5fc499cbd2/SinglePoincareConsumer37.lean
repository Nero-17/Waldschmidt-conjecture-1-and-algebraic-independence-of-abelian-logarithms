import Q484.SignedFull.SinglePoincareNormalizedV7
import Q484.SignedFull.SingleSamplingLower26
namespace Q484.HeightGrid
open Filter Q484.Height Q484.Main Q484.Scales Q484.Stopping Q484.Readout Q484.Crystal Q484.Signed
open scoped Classical
set_option maxHeartbeats 1500000
theorem singlePoincareConsumer37 {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

    {r b : ℕ} (hb : 0 < b)
    (row col : J → I) (sign n₀ : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (v₀ : I → ℂ × ℂ) (z₀ : J → ℂ) (j₀ : ℕ → ℕ) (prime : ℕ)
    (hp : prime.Prime) (hr : 0 < r) (hdet : U.det ≠ 0)
    (stop : ∀ᶠ t in atTop, let dim := Fintype.card (MarkWord I J (2*r))
      markStopped r dim (markNormalized row col sign n₀ U v₀ z₀ 0 0) (cutoff b t) (level b dim t) (j₀ t))
    :
    let dim := Fintype.card (MarkWord I J (2*r))
    let w := markNormalized row col sign n₀ U v₀ z₀ 0 0
    let z := w ∘ selectCol
    let h := pureCoordinates (2*r) z
    let scalar := fun _ : Fin (2*r) => (Sum.inl () : SingleCol I J)
    ∃ seq aux : ℕ → ℕ, PaperScale seq (fun t => degree b t (j₀ t)) ∧
      (∀ t, NeZero (seq t ^ (2*r))) ∧ (∀ t, aux t ∣ seq t ^ (2*r)) ∧
      (∀ t, ∀ l : ↥(scaledPool b j₀ t), l.val ∣ seq t ^ (2*r)) ∧
      ∀ᶠ t in atTop,
      let ε := stageError dim (level b dim t)
      let F := stageForms (symmetryForms (Col I J) (2*r)) (diagonalTensor ℂ (2*r) h) (cutoff b t) ε
      let forms := singlePullForms28 (2*r) (F (j₀ t))
      let pool := scaledPool b j₀ t
      let stage := stageSize dim (level b dim t) (j₀ t)
      0 < ε (j₀ t) ∧ equationSpace ℚ (F (j₀ t+1)) = equationSpace ℚ (F (j₀ t)) ∧
      degree b t (j₀ t) ≤ ∏ l ∈ pool, l ∧
      seq t = sampledIndex (F (j₀ t)) pool (aux t) ∧
      ConditionedAt (selectCol ∘ scalar) (pureCoordinates (2*r) w) (F (j₀ t)) pool prime (2*r) stage (aux t) ∧
      seq t = sampledIndex forms pool (aux t) ∧
      ConditionedAt scalar h forms pool prime (2*r) stage (aux t) := by
  intro dim w z h scalar
  have eq : diagonalTensor ℂ (2*r) h = pureCoordinates (2*r) w := by
    have same : z ∘ collapseCol = w := by funext i; cases i <;> rfl
    unfold h
    rw [diagonalTensor_pure,same]
  have hj : ∀ᶠ t in atTop, j₀ t < dim := stop.mono fun _ st => st.1
  have src := singlePoincareNormalizedV7 r row col sign n₀ U v₀ z₀ 0 0 hdet hb stop
    (show 2 ≤ 2*r by omega) prime hp
  refine Exists.imp (fun seq hs => ?_) src
  refine Exists.imp (fun aux ha => ?_) hs
  refine ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1,?_⟩
  filter_upwards [stop,singleSamplingDegree26 hb hj,ha.2.2.2.2] with t st hD ht
  rw [eq]
  intro ε F forms pool stage
  exact ⟨by unfold ε stageError; positivity,st.2.2.1,hD,ht⟩

#print axioms singlePoincareConsumer37
end Q484.HeightGrid
