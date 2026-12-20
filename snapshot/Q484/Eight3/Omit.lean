import Q484.Signed.CMFamily

namespace Q484.Signed

/-- Assemble the finite signed-grid conclusions over a common coefficient
field. The finite grid on b uses the index type b × Bool. -/
theorem cmFamilyOfFiniteGrids {I K L : Type*} [Field K] [Field L] [Algebra K L]
    (x : I × Bool → L)
    (grids : ∀ b : Finset I, ∃ d : Option (↥b × Bool),
      AlgebraicIndependent K
        (fun j : {j : ↥b × Bool // some j ≠ d} => x (j.val.1.val, j.val.2))) :
    (∃ d : Option (I × Bool), AlgebraicIndependent K
      (fun j : {j : I × Bool // some j ≠ d} => x j.val)) ∧
    Set.Subsingleton {j | x j = 0} := by
  have globalIndep : ∃ d : Option (I × Bool), AlgebraicIndependent K
      (fun j : {j : I × Bool // some j ≠ d} => x j.val) := by
    apply cmFamily
    intro b
    obtain ⟨d, hd⟩ := grids b
    let forget : ↥b × Bool → I × Bool := fun j => (j.1.val, j.2)
    refine ⟨d.map forget, ?_⟩
    let f : {j : I × Bool // j.1 ∈ b ∧ some j ≠ d.map forget} →
        {j : ↥b × Bool // some j ≠ d} := fun j =>
      ⟨(⟨j.val.1, j.property.1⟩, j.val.2), fun h =>
        j.property.2 (congrArg (Option.map forget) h)⟩
    exact hd.comp f (fun _ _ he => Subtype.ext
      (congrArg (fun j : {j : ↥b × Bool // some j ≠ d} => forget j.val) he))
  obtain ⟨d, hd⟩ := globalIndep
  refine ⟨⟨d, hd⟩, ?_⟩
  have hz (j : I × Bool) (hj : x j = 0) : some j = d := by
    by_contra hn
    have ht : Transcendental K (x j) := hd.transcendental ⟨j, hn⟩
    rw [hj] at ht
    exact ht isAlgebraic_zero
  intro i hi j hj
  exact Option.some.inj ((hz i hi).trans (hz j hj).symm)

end Q484.Signed

#print axioms Q484.Signed.cmFamilyOfFiniteGrids
