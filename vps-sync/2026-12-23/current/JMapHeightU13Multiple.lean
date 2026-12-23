import Q484.Signed.CommonMultiple
namespace Q484.Signed

theorem u13Multiple {I J G P : Type*} [Fintype I] [AddCommGroup G]
    {A : I → Type*} [∀ i, AddCommGroup (A i)]
    (U : ∀ i, AddSubgroup (A i)) [∀ i, Finite (A i ⧸ U i)]
    [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P] [CompactSpace P]
    (formal : OpenAddSubgroup P)
    (atBad : ∀ i, G →+ A i) (atPrime : G →+ P) (marks : J → G) :
    ∃ n : ℕ, 0 < n ∧ ∀ j,
      (∀ i, atBad i (n • marks j) ∈ U i) ∧ atPrime (n • marks j) ∈ formal := by
  obtain ⟨a,ha,hbad⟩ := common_local_multiple U
  obtain ⟨b,hb,hformal⟩ := common_compact_multiple (A := fun _ : Unit => P)
    (fun _ => formal)
  refine ⟨a*b, Nat.mul_pos ha hb, fun j => ⟨?_,?_⟩⟩
  · intro i
    rw [map_nsmul, mul_smul]
    exact hbad i _
  · rw [map_nsmul, mul_comm a b, mul_smul]
    exact hformal () _
#print axioms u13Multiple
end Q484.Signed
