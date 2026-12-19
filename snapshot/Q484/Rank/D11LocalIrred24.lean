import Mathlib

namespace Q484.Rank

/-- Local irreducibility can be checked on closed points when every
nonempty closed subset contains one. -/
theorem d11LocalIrred24 {T : Type*} [TopologicalSpace T] [ConnectedSpace T]
    (closed : ∀ F : Set T, IsClosed F → F.Nonempty → ∃ x ∈ F, IsClosed ({x} : Set T))
    (localIrred : ∀ x : T, IsClosed ({x} : Set T) →
      ∃ W : Set T, IsOpen W ∧ x ∈ W ∧ IsPreirreducible W) :
    IrreducibleSpace T := by
  have cover (x : T) : ∃ W : Set T, IsOpen W ∧ x ∈ W ∧ IsPreirreducible W := by
    let U := ⋃₀ {W : Set T | IsOpen W ∧ IsPreirreducible W}
    have ho : IsOpen U := isOpen_sUnion (fun _ h => h.1)
    have hx : x ∈ U := by
      by_contra h
      obtain ⟨y,hy,cy⟩ := closed Uᶜ ho.isClosed_compl ⟨x,h⟩
      obtain ⟨W,o,m,p⟩ := localIrred y cy
      exact hy (Set.mem_sUnion.mpr ⟨W,⟨o,p⟩,m⟩)
    obtain ⟨W,⟨o,p⟩,m⟩ := Set.mem_sUnion.mp hx
    exact ⟨W,o,m,p⟩
  have denseOpen (U : Set T) (ho : IsOpen U) (hne : U.Nonempty) : closure U = Set.univ := by
    have hc : IsClopen (closure U) := by
      refine ⟨isClosed_closure, isOpen_iff_forall_mem_open.mpr ?_⟩
      intro x hx
      obtain ⟨W,o,m,p⟩ := cover x
      refine ⟨W, ?_, o, m⟩
      intro y hy
      apply mem_closure_iff.mpr
      intro V hv hyv
      obtain ⟨z,hz,hzu⟩ := mem_closure_iff.mp hx W o m
      obtain ⟨w,_,hwv,hwu⟩ := p V U hv ho ⟨y,hy,hyv⟩ ⟨z,hz,hzu⟩
      exact ⟨w,hwv,hwu⟩
    exact hc.eq_univ (hne.mono subset_closure)
  have h : IsPreirreducible (Set.univ : Set T) := by
    intro U V hu hv hU hV
    obtain ⟨x,_,hx⟩ := hV
    have hcl : x ∈ closure U := by
      rw [denseOpen U hu (hU.mono Set.inter_subset_right)]
      exact Set.mem_univ _
    obtain ⟨y,hy,huy⟩ := mem_closure_iff.mp hcl V hv hx
    exact ⟨y,Set.mem_univ _,huy,hy⟩
  exact { toPreirreducibleSpace := { isPreirreducible_univ := h }, toNonempty := inferInstance }

#print axioms d11LocalIrred24
end Q484.Rank
