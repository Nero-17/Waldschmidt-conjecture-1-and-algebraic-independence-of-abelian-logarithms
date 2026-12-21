import Q484.SignedFull.KatoHOne22
namespace Q484.Signed
variable (p : ℕ) [Fact p.Prime] (G M : Type*) [Group G] [AddCommGroup M]
    [DistribMulAction G M] [Module ℤ_[p] M] [SMulCommClass ℤ_[p] G M]

def katoBoundaryModule35 : Submodule ℤ_[p] (G → M) where
  carrier := (signedCoboundary G M).range
  zero_mem' := (signedCoboundary G M).range.zero_mem
  add_mem' := fun ha hb => (signedCoboundary G M).range.add_mem ha hb
  smul_mem' := by
    rintro a _ ⟨m,rfl⟩
    refine ⟨a • m,?_⟩
    funext x
    change x • (a • m) - a • m = a • (x • m - m)
    rw [smul_sub, smul_comm a x m]

variable [TopologicalSpace G] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul ℤ_[p] M]

def katoCocycleModule35 : Submodule ℤ_[p] (G → M) where
  carrier := signedCocycles G M
  zero_mem' := (signedCocycles G M).zero_mem
  add_mem' := fun ha hb => (signedCocycles G M).add_mem ha hb
  smul_mem' := by
    intro a f hf
    refine ⟨hf.1.const_smul a,?_⟩
    intro x y
    change a • f (x*y) = a • f x + x • (a • f y)
    rw [hf.2, smul_add, smul_comm a x (f y)]

#print axioms katoCocycleModule35
#print axioms katoBoundaryModule35
end Q484.Signed
