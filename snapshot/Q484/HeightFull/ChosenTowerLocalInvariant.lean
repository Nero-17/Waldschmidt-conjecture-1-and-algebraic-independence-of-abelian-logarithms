import Q484.HeightFull.RankArchTorusSubgroupJoint

namespace Q484.Signed.Direct
open Q484.Upper Q484.Crystal Q484.Height Q484.HeightGrid
variable {I G B E K : Type} [LinearOrder I] [AddCommGroup G] [AddCommGroup B]
    [AddCommGroup E] {N : ℕ}
local notation "J" => PairIndex I

theorem chosenTowerLocalInvariant
    (U : AddSubgroup G) (hT : killedBy N G ≤ U)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (π : I → G →+ B)
    (ht : ∀ (a : (I → ZMod N × ZMod N) × (J → ZMod N)) (i : I),
      π i (basis.symm a).val = (β.symm (a.1 i)).val)
    (h : I → U →+ E)
    (zero : ∀ i (x : U), N • x = 0 → π i x.val = 0 → h i x = 0)
    (W : J → E → K) (b : J → ZMod N) (j : J) (a : U) :
    W j (h j.val.1 (((rankArchTorusBasis U hT basis).symm (0,b)).val + a)) =
      W j (h j.val.1 a) := by
  have hp : π j.val.1 (basis.symm (0,b)).val = 0 := by
    rw [ht]
    change (β.symm 0).val = 0
    rw [map_zero]
    rfl
  let t := (rankArchTorusBasis U hT basis).symm (0,b)
  have hz : h j.val.1 t.val = 0 := zero j.val.1 t.val t.property hp
  rw [map_add,hz,zero_add]

#print axioms chosenTowerLocalInvariant
end Q484.Signed.Direct
