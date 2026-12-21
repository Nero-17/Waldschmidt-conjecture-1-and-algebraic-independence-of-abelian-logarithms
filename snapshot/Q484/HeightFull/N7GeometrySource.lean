import Q484.Spectral.N6CanonicalExtension

namespace Q484.Spectral
open Q484.Tensor

/-- A map on the points suffices. Only placements with distinct source
points and nonzero tensors are tested. -/
def n7GeometrySource : Prop :=
  ∀ T ∈ n6CompleteTargets, ∃ U ∈ n6CatTargets, ∃ e : T.Y → U.Y,
    ∀ (S : Type) [Fintype S] (q : S → T.Y), Function.Injective q →
      ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
        V ≠ 0 → U.cost S (e ∘ q) D V = T.cost S q D V

theorem n7GeometrySourceExtension (source : n7GeometrySource) : n6InjectiveExtension := by
  intro T ht
  obtain ⟨U, hu, e, preserve⟩ := source T ht
  have t := (n6CompleteData T ht).full
  have u := (n6CompleteData U (n6CatSubset hu)).full
  refine ⟨U, hu, ⟨e, ?_⟩, preserve⟩
  intro a b hab
  by_contra hne
  let x : Fin 2 → T.Y := ![a,b]
  have hx : Function.Injective x := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [x, hne, Ne.symm hne]
  let D := fun i : Fin 2 => i ∈ ({0,1} : Finset (Fin 2)) → ZMod 2
  let V : (∀ i, D i) → ℂ :=
    fullDiagonal (({0,1} : Finset (Fin 2)) : Set (Fin 2)) (ZMod 2)
  have price : U.cost (Fin 2) (e ∘ x) D V = T.cost (Fin 2) x D V := by
    by_cases hv : V = 0
    · rw [hv,u.zero,t.zero]
    exact preserve _ x hx D V hv
  have same : U.dist (e a) (e b) = T.dist a b :=
    (u.wire (e ∘ x) 0 1 (by decide)).symm.trans
      (price.trans (t.wire x 0 1 (by decide)))
  obtain ⟨m, _, _, dt⟩ := ht.2
  obtain ⟨n, _, _, du, _⟩ := hu.2
  letI : MetricSpace T.Y := m
  letI : MetricSpace U.Y := n
  rw [hab, du, dist_self, dt] at same
  exact hne (dist_eq_zero.mp same.symm)

#print axioms n7GeometrySourceExtension
end Q484.Spectral
