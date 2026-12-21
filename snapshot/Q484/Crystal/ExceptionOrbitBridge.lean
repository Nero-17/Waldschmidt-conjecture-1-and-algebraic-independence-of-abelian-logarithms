import Q484.Crystal.DefectTheorem

namespace Q484.Crystal

theorem period_exception_orbit_union (F : Type) {K α : Type}
    [Field F] [Field K] [Algebra F K] [DecidableEq α]
    (p : α → Set K) (h : periodBounds F p)
    {G : Type*} [Group G] [MulAction G α]
    (inv : ∀ (g : G) (t : Finset α),
      Algebra.trdeg F (periodField F p (t.image (fun x => g • x))) =
      Algebra.trdeg F (periodField F p t)) :
    (∀ t, Algebra.trdeg F (periodField F p t) = ((3 * t.card : ℕ) : Cardinal)) ∨
    ∃! s : Finset α, periodDefect (periodRank F p) s = 1 ∧
      (∀ t, periodDefect (periodRank F p) t = 1 ↔ s ⊆ t) ∧
      (s : Set α) = ⋃ x ∈ (s : Set α), MulAction.orbit G x := by
  rcases period_defect_classification F p h with hall | ⟨s, hs, unique⟩
  · exact Or.inl hall
  right
  refine ⟨s, ⟨hs.1, hs.2, ?_⟩, fun t ht => unique t ⟨ht.1, ht.2.1⟩⟩
  ext y
  constructor
  · intro hy
    exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hy, (show ∃ g : G, g • y = y from
      ⟨1, one_smul G y⟩)⟩⟩
  · intro hy
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hxs, hg⟩ := Set.mem_iUnion.mp hx
    obtain ⟨g, rfl⟩ := (show ∃ g : G, g • x = y from hg)
    change g • x ∈ s
    have hm : g • x ∈ s.image (fun z => g • z) := Finset.mem_image.mpr ⟨x, hxs, rfl⟩
    rwa [period_least_stable F p inv s hs.2 g] at hm

#print axioms period_exception_orbit_union

end Q484.Crystal
