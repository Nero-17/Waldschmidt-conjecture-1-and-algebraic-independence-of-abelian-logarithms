import Q484.HeightFull.RankArchGeneratedSample
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection Q484.FourierCut
open scoped Classical

theorem chosenTowerHBDiv {I G : Type} [LinearOrder I] [AddCommGroup G]
    {N : ℕ} [NeZero N] (n : ℕ) (Q : G) (basis : killedBy N G ≃+ TorsionCoords I N)
    (x : Col I (PairIndex I) → ZMod N) :
    let U := AddSubgroup.zmultiples Q ⊔ killedBy N G
    let Y : U := ⟨orbitMarkedPoint (n • Q) basis x,rankArchOrbitMem n Q basis x⟩
    ∀ r₀ : U, r₀.val = N • Q →
    N • Y = (n*(columnSplit I N x).1.1.val) • r₀ := by
  intro U Y r₀ hr
  apply Subtype.ext
  let t := (columnSplit I N x).1.1.val
  let a := basis.symm (columnSplit I N x).1.2
  change N • (t • (n • Q) + a.val) = (n*t) • r₀.val
  rw [smul_add,show N • a.val = 0 from a.property,add_zero,hr,
    smul_comm N t,smul_comm N n,smul_comm t n,mul_smul]

#print axioms chosenTowerHBDiv
end Q484.HeightGrid
