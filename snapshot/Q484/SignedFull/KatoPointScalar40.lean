import Q484.SignedFull.KatoPointLinear36

namespace Q484.Signed
open Q484.Height
attribute [local instance] katoPointModule36 katoTateModule36

theorem katoPointScalar40 (p : ℕ) [Fact p.Prime] (E : Type*) [AddCommGroup E]
    [TopologicalSpace E] [DiscreteTopology E] :
    ContinuousConstSMul ℤ_[p] (katoTateActual28 p E) := by
  constructor
  intro a
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro n
  change Continuous (fun t : katoTateActual28 p E => katoPointProjection33 p E n (a • t))
  simp only [katoPointLinear36]
  exact (continuous_of_discreteTopology (f := fun z : killedBy (p^n) E => a • z)).comp
    (katoPointProjectionContinuous34 p n)

theorem katoPointComm40 (p : ℕ) [Fact p.Prime] (E G : Type*) [AddCommGroup E]
    [Group G] [DistribMulAction G (katoTateActual28 p E)] :
    SMulCommClass ℤ_[p] G (katoTateActual28 p E) where
  smul_comm a g x := by
    let f : katoTateActual28 p E →+ katoTateActual28 p E :=
      { toFun := fun y => g • y
        map_zero' := smul_zero g
        map_add' := fun y z => smul_add g y z }
    exact ((katoLinear28 (p := p) f (katoPointSeparated34 p)).map_smul a x).symm

#print axioms katoPointScalar40
#print axioms katoPointComm40
end Q484.Signed
