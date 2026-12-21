import JPackSevenIntegerRing
import Mathlib
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]

theorem n7_integer_compact : IsCompact (n7_integer_ring M : Set M) := by
  letI : ProperSpace M := FiniteDimensional.proper ℚ_[p] M
  have heq : (n7_integer_ring M : Set M) = Metric.closedBall (0 : M) 1 := by
    ext b
    change b ∈ n7_integer_ring M ↔ b ∈ Metric.closedBall (0 : M) 1
    rw [n7_integer_mem,Metric.mem_closedBall,dist_zero_right]
    rfl
  rw [heq]
  exact isCompact_closedBall _ _

theorem n7_integer_compact_space : CompactSpace (n7_integer_ring M) :=
  isCompact_iff_compactSpace.mp (n7_integer_compact M)

end Q484.PackSeven
