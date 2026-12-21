import Q484.Crystal.ExceptionFourAlgebraicWeights

namespace Q484.Crystal

variable {L J D : Type} [Field L] [NumberField L] [Algebra L ℂ] [Fintype J]

noncomputable def exceptionNeroWeighted (v : J → D → L) (c : J → ℂ) (d : D) : ℂ :=
  ∑ j, algebraMap L ℂ (v j d) * c j

theorem exceptionNeroWeightedAlg (v : J → D → L) (c : J → ℂ)
    (hc : ∀ j, IsAlgebraic ℚ (c j)) (d : D) :
    IsAlgebraic ℚ (exceptionNeroWeighted v c d) := by
  apply mem_algebraicClosure_iff.mp
  unfold exceptionNeroWeighted
  apply (algebraicClosure ℚ ℂ).sum_mem
  intro j _
  apply (algebraicClosure ℚ ℂ).mul_mem _ (mem_algebraicClosure_iff.mpr (hc j))
  apply mem_algebraicClosure_iff.mpr
  exact IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ L ℂ)
    (Algebra.IsAlgebraic.isAlgebraic (v j d))

variable [Fintype D]

theorem exceptionNeroWeightedRow (v : J → D → L) (c : J → ℂ) (a : D → L) :
    (∑ d, algebraMap L ℂ (a d) * exceptionNeroWeighted v c d) =
      ∑ j, algebraMap L ℂ (∑ d, a d * v j d) * c j := by
  simp only [exceptionNeroWeighted, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm

theorem exceptionNeroWeightedRat (v : J → D → L) (c : J → ℂ)
    (R : D → D → ℚ) (d : D) :
    (∑ e, (R d e : ℂ) * exceptionNeroWeighted v c e) =
      exceptionNeroWeighted (fun j i => ∑ e, (R i e : L) * v j e) c d := by
  simpa only [map_ratCast, exceptionNeroWeighted] using
    exceptionNeroWeightedRow v c (fun e => (R d e : L))

theorem exceptionNeroWeightedKill (v : J → D → L) (c : J → ℂ)
    (hc : LinearIndependent L c) (a : D → L) :
    (∑ d, algebraMap L ℂ (a d) * exceptionNeroWeighted v c d) = 0 ↔
      ∀ j, (∑ d, a d * v j d) = 0 := by
  rw [exceptionNeroWeightedRow]
  constructor
  · intro h
    apply Fintype.linearIndependent_iff.mp hc (fun j => ∑ d, a d * v j d)
    simpa only [Algebra.smul_def] using h
  · intro h
    simp [h]

theorem exceptionNeroWeightTable (v : J → D → L) :
    ∃ c : J → ℂ, LinearIndependent L c ∧ (∀ j, IsAlgebraic ℚ (c j)) ∧
      (∀ d, IsAlgebraic ℚ (exceptionNeroWeighted v c d)) ∧
      ∀ a : D → L, (∑ d, algebraMap L ℂ (a d) * exceptionNeroWeighted v c d) = 0 ↔
        ∀ j, (∑ d, a d * v j d) = 0 := by
  obtain ⟨c, hc, ha⟩ := exceptionFourAlgebraicWeights L J
  exact ⟨c, hc, ha, exceptionNeroWeightedAlg v c ha, exceptionNeroWeightedKill v c hc⟩

#print axioms exceptionNeroWeightedAlg
#print axioms exceptionNeroWeightedRow
#print axioms exceptionNeroWeightedRat
#print axioms exceptionNeroWeightedKill
#print axioms exceptionNeroWeightTable
end Q484.Crystal
