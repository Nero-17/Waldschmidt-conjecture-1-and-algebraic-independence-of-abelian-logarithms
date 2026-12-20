import Q484.SignedFull.SinglePoincareTotalV7
import Q484.Height.MarkedForms
import Q484.SignedFull.TotalSamplingJointV7
import Q484.SignedFull.SinglePoincareJointV7
import Q484.SignedFull.SingleJointPowerV7
import Q484.SignedFull.SinglePullStop28
import Q484.SignedFull.ScaledSampling

namespace Q484.Height
open Filter Q484.Main Q484.Signed Q484.Scales Q484.Crystal Q484.Stopping Q484.Readout
open scoped Classical

set_option maxHeartbeats 3500000 in
theorem singlePoincareNormalizedV7 {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (r₀ : ℕ) (row col : J → I) (sign n : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (v : I → ℂ × ℂ) (z : J → ℂ) (u : I → ℂ × ℂ) (c : J → ℂ) (hU : U.det ≠ 0)
    {b : ℕ} (hb : 0 < b) {j : ℕ → ℕ}
    (stop : ∀ᶠ t in atTop, let d := Fintype.card (MarkWord I J (2*r₀))
      markStopped r₀ d (markNormalized row col sign n U v z u c) (cutoff b t) (level b d t) (j t))
    {k₁ : ℕ} (hk : 2 ≤ k₁) (p : ℕ) (hp : p.Prime) :
    let d := Fintype.card (MarkWord I J (2*r₀))
    let h := pureCoordinates (2*r₀) (markNormalized row col sign n U v z u c)
    let e := fun _ : Fin (2*r₀) => (Sum.inl () : SingleCol I J)
    let F := fun t => stageForms (symmetryForms (Col I J) (2*r₀)) h (cutoff b t)
      (stageError d (level b d t)) (j t)
    let P := scaledPool b j
    ∃ seq aux : ℕ → ℕ, PaperScale seq (fun t => degree b t (j t)) ∧
      (∀ t, NeZero (seq t ^ k₁)) ∧ (∀ t, aux t ∣ seq t ^ k₁) ∧
      (∀ t, ∀ l : ↥(P t), l.val ∣ seq t ^ k₁) ∧
      ∀ᶠ t in atTop, seq t = sampledIndex (F t) (P t) (aux t) ∧
        ConditionedAt (selectCol ∘ e) h (F t) (P t) p k₁
          (stageSize d (level b d t) (j t)) (aux t) ∧
        seq t = sampledIndex (singlePullForms28 (2*r₀) (F t)) (P t) (aux t) ∧
        ConditionedAt e (fun a => h (selectCol ∘ a)) (singlePullForms28 (2*r₀) (F t))
          (P t) p k₁ (stageSize d (level b d t) (j t)) (aux t) := by
  let w := markNormalized row col sign n U v z u c
  have eq : (w ∘ selectCol) ∘ collapseCol = w := by
    funext i
    cases i <;> rfl
  have hs : ∀ᶠ t in atTop, let d := Fintype.card (MarkWord I J (2*r₀))
      markStopped r₀ d ((w ∘ selectCol) ∘ collapseCol) (cutoff b t) (level b d t) (j t) := by
    rw [eq]
    exact stop
  have result := singlePoincareTotalV7 r₀ (w ∘ selectCol) hU hb hs hk p hp
  rw [eq] at result
  exact result

#print axioms singlePoincareNormalizedV7
end Q484.Height
