import Q484.SignedFull.KatoSection22
import Q484.Signed.CyclotomicFinite

namespace Q484.Signed

theorem katoAdjacent23 (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let N := (cyclotomicLayer p (n+1)).comap (cyclotomicLayer p n).subtype
    let π := QuotientGroup.mk' N
    Finite ((cyclotomicLayer p n) ⧸ N) ∧
    ∃ e : π.ker ≃* (cyclotomicLayer p (n+1)), Continuous e ∧ Continuous e.symm ∧
      ∀ x, (e x).val = x.val.val := by
  intro N π
  letI : CompactSpace (cyclotomicLayer p n) :=
    isCompact_iff_compactSpace.mp (cyclotomicLayer_closed p n).isCompact
  have h (x : cyclotomicLayer p n) :
      x ∈ π.ker ↔ x.val ∈ cyclotomicLayer p (n+1) := by
    change (QuotientGroup.mk x : (cyclotomicLayer p n) ⧸ N) = 1 ↔ _
    exact QuotientGroup.eq_one_iff x
  let e : π.ker ≃* (cyclotomicLayer p (n+1)) :=
    { toFun := fun x => ⟨x.val.val, (h x.val).mp x.property⟩
      invFun := fun x =>
        ⟨⟨x.val, cyclotomicLayer_antitone p (Nat.le_succ n) x.property⟩, (h _).mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨N.quotient_finite_of_isOpen
    ((cyclotomicLayer_open p (n+1)).preimage continuous_subtype_val), e, ?_, ?_, fun _ => rfl⟩
  · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  · exact (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem katoCorUnique23 {G Δ M : Type*} [Group G] [Group Δ] [Fintype Δ]
    [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace G]
    [TopologicalSpace M] [IsTopologicalAddGroup M]
    (π : G →* Δ) (s t : Δ → G) (hs : ∀ x, π (s x) = x) (ht : ∀ x, π (t x) = x)
    (c d : katoHOne22 π.ker M →+ katoHOne22 G M)
    (hc : ∀ (a : katoHOne22 π.ker M) (f : π.ker → M), a.val = QuotientAddGroup.mk f →
      (c a).val = QuotientAddGroup.mk (katoTransfer22 π s hs f))
    (hd : ∀ (a : katoHOne22 π.ker M) (f : π.ker → M), a.val = QuotientAddGroup.mk f →
      (d a).val = QuotientAddGroup.mk (katoTransfer22 π t ht f)) : c = d := by
  apply AddMonoidHom.ext
  intro a
  apply Subtype.ext
  obtain ⟨f,hf,he⟩ := a.property
  rw [hc a f he.symm, hd a f he.symm]
  exact QuotientAddGroup.eq_iff_sub_mem.mpr (katoSection22 π t s ht hs f hf.2)

#print axioms katoAdjacent23
#print axioms katoCorUnique23
end Q484.Signed
