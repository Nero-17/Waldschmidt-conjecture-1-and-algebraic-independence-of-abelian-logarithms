import Q484.SignedFull.KatoHTrace22
namespace Q484.Signed
variable {G Δ M : Type*} [Group G] [Group Δ] [AddCommGroup M] [DistribMulAction G M]
    (π : G →* Δ)

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousSMul G M]

theorem katoHTraceStrong23 [Fintype Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]
    (s : Δ → G) (hs : ∀ x, π (s x) = x) (hπ : Continuous π) :
    ∃ (res : katoHOne22 G M →+ katoHOne22 π.ker M)
      (cor : katoHOne22 π.ker M →+ katoHOne22 G M)
      (act : Δ → katoHOne22 π.ker M →+ katoHOne22 π.ker M),
      (∀ (a : katoHOne22 G M) (f : G → M), a.val = QuotientAddGroup.mk f →
        (res a).val = QuotientAddGroup.mk (fun n : π.ker => f n)) ∧
      (∀ (a : katoHOne22 π.ker M) (f : π.ker → M), a.val = QuotientAddGroup.mk f →
        (cor a).val = QuotientAddGroup.mk (katoTransfer22 π s hs f)) ∧
      (∀ x (b : katoHOne22 π.ker M) (f : π.ker → M), b.val = QuotientAddGroup.mk f →
        (act x b).val = QuotientAddGroup.mk (katoConjCochain22 π (s x) f)) ∧
      (∀ b, res (cor b) = ∑ x : Δ, act x b) ∧
      ∀ a, cor (res a) = Fintype.card Δ • a := by
  obtain ⟨res, cor, hr, hc, deg⟩ := katoHOneDegree22 (M := M) π s hs hπ
  choose act ha using fun x => katoConjDesc22 (M := M) π (s x)
  refine ⟨res, cor, act, hr, hc, ha, ?_, deg⟩
  intro b
  obtain ⟨f, _, he⟩ := b.property
  apply Subtype.ext
  let q := QuotientAddGroup.mk' (signedCoboundary π.ker M).range
  change (res (cor b)).val = (katoHOne22 π.ker M).subtype (∑ x : Δ, act x b)
  rw [hr _ _ (hc b f he.symm), map_sum]
  have eq : (fun n : π.ker => katoTransfer22 π s hs f n) =
      ∑ x : Δ, katoConjCochain22 π (s x) f := by
    funext n
    rw [Finset.sum_apply]
    exact katoTransferTrace22 π s hs f n
  rw [eq]
  change q (∑ x : Δ, katoConjCochain22 π (s x) f) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun x _ => (ha x b f he.symm).symm)

#print axioms katoHTraceStrong23
end Q484.Signed
