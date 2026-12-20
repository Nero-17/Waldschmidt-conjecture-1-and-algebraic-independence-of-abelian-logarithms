import Q484.TraceFull.RoundPhysical
import Q484.Spectral.TargetGeometry

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Real
open scoped Classical

/-- Only the nonnegative test and its sublevel set enter roundPhysicalNetwork.
Ordinary-system additivity is applied later to the original systems. -/
noncomputable def commonTest {X : Type} (P : X → Prop) (base : ℝ) (_ : Unit) (V : X) : ℝ :=
  if P V then exp (base * log 2) else exp ((base + 1) * log 2)

theorem common_test {X : Type} (P : X → Prop) (base : ℝ) :
    (∀ b V, 0 ≤ commonTest P base b V) ∧
    (∀ b V, P V → commonTest P base b V ≤ exp (base * log 2 / 1)) ∧
    (∀ V, 1 * (log (commonTest P base () V) / log 2) ≤ base → P V) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro b V
    unfold commonTest
    split <;> exact (exp_pos _).le
  · intro b V hV
    simp only [commonTest, if_pos hV, div_one, le_refl]
  · intro V hV
    by_contra h
    rw [commonTest, if_neg h, log_exp, mul_div_cancel_right₀ _ h2.ne', one_mul] at hV
    linarith

#print axioms common_test
end Q484.Unnumbered20
