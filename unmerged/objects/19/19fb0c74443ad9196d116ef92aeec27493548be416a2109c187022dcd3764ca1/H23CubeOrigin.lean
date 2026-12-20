import Q484.HeightFull.H23Cube
import Q484.HeightFull.MarkedArchSigmaExists
namespace Q484.Height
open Q484.HeightFull Filter
theorem h23CubeOrigin {L T A : Type} [Field L] [Algebra L ℂ]
    [AddCommGroup T] [AddCommGroup A] [Infinite A]
    (i : Additive Lˣ →+ T) (p : T →+ A)
    (ker : ∀ y, p y = 0 ↔ ∃ m, i m = y)
    (s : A → T) (sec : ∀ x, p (s x) = x)
    (frame : T → ℂ)
    (translate : ∀ m y, frame (i m + y) = algebraMap L ℂ (m.toMul : L) * frame y)
    (normal : ∀ x, frame (s x) = 1)
    {g₂ : L} {X Y : A → L} {S : ℂ → ℂ} {log : A → ℂ}
    (d : MarkedArchSigmaData (algebraMap L ℂ) g₂ X Y S log)
    (q : A) (c : ℂ)
    (origin : s 0 = 0) (generic : ∀ x, x ≠ 0 → ∀ᶠ y in cofinite, ∃ m, i m = s x + s y - s (x + y) ∧
      algebraMap L ℂ (m.toMul : L) = sigmaMultiply S (log x) (log y) (log q)) :
    ∀ y z, frame (y + z) = frame y * frame z *
      cubeValue (sigmaLead (thetaRigid c S)) (log (p y)) (log (p z)) (log q) := by
  apply h23Cube i p ker s sec frame translate normal d q c
  intro x
  by_cases hx : x = 0
  · subst x
    apply Filter.Eventually.of_forall
    intro y
    refine ⟨0, ?_, ?_⟩
    · simp [origin]
    · rw [d.zeroValue]
      change algebraMap L ℂ (1 : L) = 1
      exact map_one _
  exact generic x hx
#print axioms h23CubeOrigin
end Q484.Height
