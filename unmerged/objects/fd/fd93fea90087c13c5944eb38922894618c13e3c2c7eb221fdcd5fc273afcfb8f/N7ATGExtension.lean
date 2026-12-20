import Q484.HeightFull.N7GeometrySource
namespace Q484.Spectral
def n7PositiveExtension : Prop :=
  ∀ T ∈ n6CompleteTargets, ∃ U ∈ n6CatTargets, ∃ e : T.Y → U.Y,
    ∀ (S : Type) [Fintype S] (q : S → T.Y), Function.Injective q →
      ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
        V ≠ 0 → (∃ i j, 0 < T.dist (q i) (q j)) → U.cost S (e ∘ q) D V = T.cost S q D V

theorem n7ATGExtension (src : n7PositiveExtension) : n7GeometrySource := by
  intro T ht
  obtain ⟨U,hu,e,hp⟩ := src T ht
  refine ⟨U,hu,e,?_⟩
  intro S _ q hq D _ V hv
  by_cases h : ∃ i j, 0 < T.dist (q i) (q j)
  · exact hp S q hq D V hv h
  obtain ⟨m,_,hne,hd⟩ := ht.2
  letI : MetricSpace T.Y := m
  obtain ⟨y,hy⟩ : ∃ y, q = fun _ => y := by
    cases isEmpty_or_nonempty S with
    | inl hs => exact ⟨hne.some,funext fun i => isEmptyElim i⟩
    | inr hs =>
      obtain ⟨j⟩ := hs
      refine ⟨q j,funext fun i => ?_⟩
      by_contra ne
      exact h ⟨i,j,by rw [hd]; exact dist_pos.mpr ne⟩
  rw [hy]
  exact ((n6CompleteData U (n6CatSubset hu)).full.collapse S (e y) D V hv).trans
    ((n6CompleteData T ht).full.collapse S y D V hv).symm
#print axioms n7ATGExtension
end Q484.Spectral
