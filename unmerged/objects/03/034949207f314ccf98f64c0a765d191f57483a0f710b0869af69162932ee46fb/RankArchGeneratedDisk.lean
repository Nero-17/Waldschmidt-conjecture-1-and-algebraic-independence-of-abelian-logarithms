import Q484.HeightComplex.RankArchDiskSubgroup
import Q484.Height.VectorTorsion
namespace Q484.Height
variable {G B E : Type} [AddCommGroup G] [AddCommGroup B] [AddCommGroup E]
    (N : ℕ) (π : G →+ B) (Q : G)
local notation "U" => (AddSubgroup.zmultiples Q ⊔ killedBy N G : AddSubgroup G)

theorem rankArchGeneratedDisk (R : G) (hQ : N • Q = R) (H : AddSubgroup B)
    (small : π R ∈ H) (x : U) : x.val ∈ rankArchDiskSubgroup π H N := by
  have h : Q ∈ rankArchDiskSubgroup π H N := by
    rw [rankArchDisk_mem,← map_nsmul,hQ]
    exact small
  obtain ⟨u,hu,a,ha,e⟩ := AddSubgroup.mem_sup.mp x.property
  obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hu
  rw [← e]
  exact (rankArchDiskSubgroup π H N).add_mem
    ((rankArchDiskSubgroup π H N).zsmul_mem h k)
    (rankArchDisk_torsion π H (show N • a = 0 from ha))

theorem rankArchGeneratedInvariant (h : U →+ E)
    (zero : ∀ x : U, N • x = 0 → π x.val = 0 → h x = 0)
    (a : U) (t : G) (ht : N • t = 0) (hp : π t = 0) :
    ∃ hm : t+a.val ∈ U, h ⟨t+a.val,hm⟩ = h a := by
  have mem : t ∈ U := (show killedBy N G ≤ U from le_sup_right) (show t ∈ killedBy N G from ht)
  let z : U := ⟨t,mem⟩
  refine ⟨(U).add_mem mem a.property,?_⟩
  change h (z+a) = h a
  rw [map_add,zero z (Subtype.ext ht) hp,zero_add]

#print axioms rankArchGeneratedDisk
#print axioms rankArchGeneratedInvariant
end Q484.Height
