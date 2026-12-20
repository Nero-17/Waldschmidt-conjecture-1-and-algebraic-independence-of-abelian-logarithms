import Q484.CMGrid25.Physical

namespace Q484.Signed
open Q484.Crystal Q484.Height Q484.HeightGrid MvPolynomial
open scoped Classical

theorem cm_empty_aeval {T K : Type} [IsEmpty T] [Field K] [CharZero K]
    (x : T → K) (f : MvPolynomial T ℚ) (hx : aeval x f = 0) : f = 0 := by
  have h : ∃ q : ℚ, f = C q := by
    clear hx
    induction f using MvPolynomial.induction_on with
    | C q => exact ⟨q,rfl⟩
    | add f g hf hg =>
      obtain ⟨q,rfl⟩ := hf
      obtain ⟨r,rfl⟩ := hg
      exact ⟨q+r,(map_add C q r).symm⟩
    | mul_X _ i _ => exact isEmptyElim i
  obtain ⟨q,rfl⟩ := h
  have hq : q = 0 := by simpa using hx
  rw [hq,map_zero]

theorem cm_empty_pair_grids {I K : Type} [IsEmpty I] [LinearOrder I]
    [Field K] [CharZero K]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (frame : (I → K) → MarkIndex I (PairIndex I) → K) :
    ∃ chi U, HasMarkedGrids U (frame chi) := by
  letI : IsEmpty (PairIndex I) := ⟨fun e => isEmptyElim e.val.1⟩
  refine ⟨fun _ => 0, 1, ?_⟩
  intro f hf hx
  exact (hf (cm_empty_aeval _ f hx)).elim

end Q484.Signed
