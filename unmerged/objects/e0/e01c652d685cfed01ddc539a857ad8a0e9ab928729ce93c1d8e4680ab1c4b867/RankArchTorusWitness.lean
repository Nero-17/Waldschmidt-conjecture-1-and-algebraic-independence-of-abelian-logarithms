import Q484.HeightFull.RankArchTorusLocalJoint
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection
open scoped Classical
variable {I B G : Type} [LinearOrder I] [AddCommGroup B] [AddCommGroup G]
    {N : ℕ} [NeZero N]

theorem rankArchTorusWitness
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (U : AddSubgroup G) (hT : killedBy N G ≤ U)
    (H : AddSubgroup B) (free : ∀ b ∈ H, N • b = 0 → b = 0)
    (π : I → G →+ B)
    (ht : ∀ (a : (I → ZMod N × ZMod N) × (PairIndex I → ZMod N)) (i : I),
      π i (basis.symm a).val = (β.symm (a.1 i)).val)
    (hN : 4 < N * N) (R : G) (small : ∀ i, π i R ∈ H) :
    ∃ a : U, N • a = 0 ∧ ∀ i, rankArchTorusRow (π i) H a.val ≠ 0 ∧
       rankArchTorusRow (π i) H (R + a.val) ≠ 0 := by
  have hn : 1 < N := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  letI : Fact (1 < N) := ⟨hn⟩
  let a := basis.symm (fun _ => (1,0),0)
  have ha : N • a.val = 0 := a.property
  refine ⟨⟨a.val,hT a.property⟩,Subtype.ext ha,fun i => ?_⟩
  have ne : rankArchTorusRow (π i) H a.val ≠ 0 := by
    intro h
    have mem := (rankArchTorusRow_zero (π i) H a.val).mp h
    have hzero := free _ mem (by rw [← map_nsmul,ha,map_zero])
    unfold a at hzero
    rw [ht] at hzero
    have eq : β.symm (1,0) = 0 := Subtype.ext hzero
    have bad := β.symm.injective (eq.trans (map_zero β.symm).symm)
    exact one_ne_zero (congrArg Prod.fst bad)
  refine ⟨ne,?_⟩
  rwa [map_add,(rankArchTorusRow_zero (π i) H R).mpr (small i),zero_add]
#print axioms rankArchTorusWitness
end Q484.HeightGrid

