import Q484.Height.BernardiHeightMap
import Q484.Signed.CommonMultiple

namespace Q484.Height
open Filter Topology Q484.Signed

theorem markedOrbitLocalNear {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [CompactSpace A]
    [T2Space A] [TotallyDisconnectedSpace A] (loc : G →+ A) {P : G → Prop}
    (near : ∀ᶠ x in comap loc (𝓝 0), P x) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : G, P (n • x) := by
  obtain ⟨U,hu,H⟩ := bernardi_neighborhood loc near
  let : (U.comap loc).FiniteIndex := bernardi_comap_finiteIndex loc U hu
  obtain ⟨n,hn,mem⟩ := common_local_multiple (A := fun _ : Unit => G) (fun _ => U.comap loc)
  exact ⟨n,hn,fun x => H _ (mem () x)⟩

#print axioms markedOrbitLocalNear
end Q484.Height

