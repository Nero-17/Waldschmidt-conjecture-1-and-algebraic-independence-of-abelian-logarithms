import Q484.HeightFull.ChosenBatches

namespace Q484.Height
open Q484.HeightGrid Q484.Crystal Q484.Readout MvPolynomial
variable {I J : Type}

theorem markParamNonempty [Nonempty I] : Nonempty (MarkParam I J) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨.inr i⟩

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem chosenEmpty {row col : J → I} {e n : ℤ}
    {U : Matrix (Fin 2) (Fin 2) ℂ} {v : I → ℂ × ℂ} {z : J → ℂ}
    {p : ℕ} [Fact p.Prime] {x : MarkParam I J → ℚ_[p]}
    (hempty : ¬ Nonempty (MarkParam I J)) :
    ChosenBatches row col e n U v z p x := by
  intro f _ hz a ha
  exfalso
  apply ha
  let k := aeval (fun i => (a i : ℚ)) f
  have eq (L : Type) [Field L] [CharZero L] (y : MarkIndex I J → L) :
      algebraMap ℚ L k = aeval y f := by
    change ((Algebra.ofId ℚ L).comp (aeval (fun i => (a i : ℚ)))) f = _
    congr 1
    ext i
    exact (hempty ⟨.inl i⟩).elim
  have hk : k = 0 := (map_eq_zero_iff (algebraMap ℚ ℚ_[p])
    (algebraMap ℚ ℚ_[p]).injective).mp ((eq _ (projectMarks x)).trans hz)
  rw [← eq, hk, map_zero]

#print axioms markParamNonempty
#print axioms chosenEmpty
end Q484.Height
