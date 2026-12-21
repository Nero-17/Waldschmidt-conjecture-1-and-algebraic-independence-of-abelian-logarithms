import Q484.SignedFull.KatoCochainModule35
namespace Q484.Signed
variable (p : ℕ) [Fact p.Prime] (G M : Type*) [Group G] [AddCommGroup M]
    [DistribMulAction G M] [Module ℤ_[p] M] [SMulCommClass ℤ_[p] G M]
    [TopologicalSpace G] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul ℤ_[p] M]

noncomputable def katoHOneImage35 :
    Submodule ℤ_[p] ((G → M) ⧸ katoBoundaryModule35 p G M) :=
  (katoCocycleModule35 p G M).map (katoBoundaryModule35 p G M).mkQ

noncomputable def katoHOneModule35 : Module ℤ_[p] (katoHOne22 G M) :=
  inferInstanceAs (Module ℤ_[p] (katoHOneImage35 p G M))

noncomputable def katoHOneProjection35 :
    letI := katoHOneModule35 p G M
    katoCocycleModule35 p G M →ₗ[ℤ_[p]] katoHOne22 G M :=
  ((katoBoundaryModule35 p G M).mkQ.comp (katoCocycleModule35 p G M).subtype).codRestrict
    (katoHOneImage35 p G M) (fun f => ⟨f.val,f.property,rfl⟩)

theorem katoHOneProjection35_apply (f : katoCocycleModule35 p G M) :
    (katoHOneProjection35 p G M f).val = QuotientAddGroup.mk f.val := rfl

#print axioms katoHOneModule35
#print axioms katoHOneProjection35_apply
end Q484.Signed
