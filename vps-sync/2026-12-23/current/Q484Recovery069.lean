import Q484Recovery074
import JActualAppChainExpense
import Q484.Spectral.DirectSum
namespace Q484.Spectral
open Real
open scoped Classical
set_option maxHeartbeats 2400000

theorem recovery069_step {s d : ℕ} {C H : Type} [Fintype C] [Fintype H]
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (V : Fin s → Bool → Matrix H H ℂ) (A B : Fin s → Matrix (C × H) (C × H) ℂ)
    (form : ∀ j : Fin s, ∀ w (u v : C × H), M w j.rev.val u v =
      wireEnd u.1 v.1 * V j (decide (w j.rev = 1)) u.2 v.2 +
      (if decide (w j.rev = 1) then A j else B j) u v)
    (Q : OrdinarySystem (ExtendedSites s)) (cost : ℕ → ℝ) (a : ℝ) (ha : 0 < a)
    (bound : ∀ j : Fin s,
      Q.placed (stepSite j) (correctionTarget C H) (actualStep (V j) 0 0) +
      Q.placed (stepSite j) (correctionTarget C H) (actualStep 0 (A j) (B j)) ≤
        exp (cost j.rev.val * log 2 / a)) :
    ∀ j : Fin s, Q.value (transferInput s d C H) (chainFactor M R L (.inl j)) ≤
      exp (cost j.rev.val * log 2 / a) := by
  intro j
  obtain ⟨X,hX⟩ := stepRestriction M R L j (V j) (A j) (B j) (form j)
  rw [hX]
  let D := incidenceBasis (stepSite j) (correctionTarget C H)
  let parts : Bool → (∀ i, D i) → ℂ := fun b =>
    incidenceTensor (stepSite j) (correctionTarget C H)
      (if b then actualStep (V j) 0 0 else actualStep 0 (A j) (B j))
  have split : incidenceTensor (stepSite j) (correctionTarget C H)
      (actualStep (V j) (A j) (B j)) = ∑ b, parts b := by
    rw [Fintype.sum_bool]
    funext x
    simp [parts, incidenceTensor, actualStep] <;> exact Or.inr rfl
  rw [split]
  refine (Q.mono _ _ X _).trans ?_
  refine (spectral_sum_le (d := D) parts (Q.value D)
    (Q.value (fun i => Bool × D i)) (Q.mono _ _) (Q.add D Bool)).trans ?_
  rw [Fintype.sum_bool]
  have hb := bound j
  unfold OrdinarySystem.placed at hb
  convert hb using 1 <;> congr!
end Q484.Spectral
