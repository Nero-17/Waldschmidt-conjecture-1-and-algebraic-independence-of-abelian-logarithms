import Q484.HeightGrid.SeriesBudget
namespace Q484.HeightGrid
open Q484.Crystal Q484.Readout MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

theorem n17Truncate {I J F T : Type} [Field F] (S : MarkSeries I J F T)
    (c : I → F) (C₁ P : ℝ) (d : ℕ)
    (hj : ∀ n ≤ ⌈C₁*P⌉₊, ∀ b ∈ S.terms n, (S.jet n b).totalDegree ≤ d) :
    let A := ⌈C₁*P⌉₊
    let R := MvPolynomial (MarkParam I J) F
    let raw : MvPolynomial (MarkParam I J) R :=
      ∑ n ∈ Finset.range (A+1), ∑ b ∈ S.terms n,
        C (S.jet n b) * ∏ j, X (S.index n b j)
    raw.totalDegree ≤ A ∧
      eval (smallCoordinate (J := J) c) raw = jetCut (S.layer c) A ∧
      (jetCut (S.layer c) A).totalDegree ≤ A + d := by
  intro A R raw
  refine ⟨?_,?_,S.trunc_degree c A d hj⟩
  · unfold raw
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
    intro n hn
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
    intro b _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    have h : n ≤ A := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    simpa using h
  · simp [raw,jetCut,MarkSeries.layer,markedLayer,map_sum,map_prod]
end
end Q484.HeightGrid
