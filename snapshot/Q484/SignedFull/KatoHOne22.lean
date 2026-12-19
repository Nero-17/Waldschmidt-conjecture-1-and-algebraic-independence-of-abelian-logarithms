import Q484.SignedFull.KatoDegree22

namespace Q484.Signed

def katoHOne22 (G M : Type*) [Group G] [AddCommGroup M] [DistribMulAction G M]
    [TopologicalSpace G] [TopologicalSpace M] [IsTopologicalAddGroup M] :
    AddSubgroup ((G → M) ⧸ (signedCoboundary G M).range) :=
  (signedCocycles G M).map (QuotientAddGroup.mk' (signedCoboundary G M).range)

theorem katoHOneDegree22 {G Δ M : Type*} [Group G] [Group Δ] [Fintype Δ]
    [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Δ] [DiscreteTopology Δ] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousSMul G M]
    (π : G →* Δ) (s : Δ → G) (hs : ∀ x, π (s x) = x) (hπ : Continuous π) :
    ∃ (res : katoHOne22 G M →+ katoHOne22 π.ker M)
      (cor : katoHOne22 π.ker M →+ katoHOne22 G M),
      (∀ (a : katoHOne22 G M) (f : G → M), a.val = QuotientAddGroup.mk f →
        (res a).val = QuotientAddGroup.mk (fun n : π.ker => f n)) ∧
      (∀ (a : katoHOne22 π.ker M) (f : π.ker → M), a.val = QuotientAddGroup.mk f →
        (cor a).val = QuotientAddGroup.mk (katoTransfer22 π s hs f)) ∧
      ∀ a, cor (res a) = Fintype.card Δ • a := by
  obtain ⟨c, rep, deg⟩ := katoDegreeQuotient22 (M := M) π s hs
  let r : (G → M) →+ (π.ker → M) :=
    { toFun := fun f n => f n
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let R := QuotientAddGroup.map (signedCoboundary G M).range
    (signedCoboundary π.ker M).range r (by
      rintro _ ⟨m, rfl⟩
      exact ⟨m, rfl⟩)
  have hr (a : katoHOne22 G M) : R a.val ∈ katoHOne22 π.ker M := by
    obtain ⟨f, hf, he⟩ := a.property
    rw [← he]
    exact ⟨r f, ⟨hf.1.comp continuous_subtype_val, fun x y => hf.2 x y⟩, rfl⟩
  have hc (a : katoHOne22 π.ker M) : c a.val ∈ katoHOne22 G M := by
    obtain ⟨f, hf, he⟩ := a.property
    rw [← he]
    exact ⟨katoTransfer22 π s hs f, ⟨katoTransferContinuous22 π s hs hπ f hf.1,
      katoTransferCocycle22 π s hs f hf.2⟩, (rep f).symm⟩
  refine ⟨(R.comp (katoHOne22 G M).subtype).codRestrict _ hr,
    (c.comp (katoHOne22 π.ker M).subtype).codRestrict _ hc, ?_, ?_, ?_⟩
  · intro a f he
    change R a.val = _
    rw [he]
    rfl
  · intro a f he
    change c a.val = _
    rw [he]
    exact rep f
  · intro a
    apply Subtype.ext
    change c (R a.val) = Fintype.card Δ • a.val
    obtain ⟨f, hf, he⟩ := a.property
    rw [← he]
    exact deg f hf.2

#print axioms katoHOneDegree22
end Q484.Signed
