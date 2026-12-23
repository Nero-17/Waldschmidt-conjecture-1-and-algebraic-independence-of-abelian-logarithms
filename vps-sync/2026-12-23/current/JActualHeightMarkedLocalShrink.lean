import Q484.Height.BernardiLocalOpen
import JActualHeightMarkedMultiple
namespace Q484.Height
open Filter Topology
theorem actualMarkedLocalShrink {G E K : Type*} [AddCommGroup G] [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] [Add K]
    {J : Type*} [Finite J] {C : J → Type*} [∀ j, AddCommGroup (C j)] [∀ j, Finite (C j)]
    (bad : ∀ j, G →+ C j) (loc : G →+ E) (l : E → K)
    (h : ∀ᶠ z : E × E in 𝓝 0, l (z.1 + z.2) = l z.1 + l z.2)
    (V : Set E) (hv : V ∈ 𝓝 (0 : E)) :
    ∃ n : ℕ, 0 < n ∧ (∀ P : G, (∀ j, bad j (n • P) = 0) ∧ loc (n • P) ∈ V) ∧
      ∀ P Q : G, loc (n • P) + loc (n • Q) ∈ V ∧
        l (loc (n • P) + loc (n • Q)) = l (loc (n • P)) + l (loc (n • Q)) := by
  obtain ⟨U,ho,law⟩ := bernardi_local_open l h
  obtain ⟨A,ha,sub⟩ := bernardi_shrink (inter_mem hv (ho.mem_nhds U.zero_mem))
  obtain ⟨n,hn,mem⟩ := actualMarkedMultiple bad loc A ha
  refine ⟨n,hn,fun P => ⟨(mem P).1,(sub (mem P).2).1⟩,?_⟩
  intro P Q
  exact ⟨(sub (A.add_mem (mem P).2 (mem Q).2)).1,
    law _ (sub (mem P).2).2 _ (sub (mem Q).2).2⟩
end Q484.Height
