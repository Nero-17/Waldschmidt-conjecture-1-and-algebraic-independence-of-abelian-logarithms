import Q484.Spectral.N6CanonicalFlux
import Q484.HeightFull.N6ExtensionInjective

namespace Q484.Spectral
open Q484.Tensor

def n6InjectiveExtension : Prop :=
  ∀ T ∈ n6CompleteTargets, ∃ U ∈ n6CatTargets, ∃ e : T.Y ↪ U.Y,
    ∀ (S : Type) [Fintype S] (q : S → T.Y), Function.Injective q →
      ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
        V ≠ 0 → U.cost S (e ∘ q) D V = T.cost S q D V

theorem n6CanonicalExtension (src : n6InjectiveExtension) :
    n6SpectralExtension n6CompleteTargets n6CatTargets := by
  intro T ht
  obtain ⟨U, hu, e, h⟩ := src T ht
  have t := (n6CompleteData T ht).full
  have u := (n6CompleteData U (n6CatSubset hu)).full
  have cost := n6ExtensionInjective t u e h
  refine ⟨U,hu,e,?_,cost⟩
  intro a b
  let x : Fin 2 → T.Y := ![a,b]
  let D := fun i : Fin 2 => i ∈ ({0,1} : Finset (Fin 2)) → ZMod 2
  let V : (∀ i, D i) → ℂ :=
    fullDiagonal (({0,1} : Finset (Fin 2)) : Set (Fin 2)) (ZMod 2)
  have price : U.cost (Fin 2) (e ∘ x) D V = T.cost (Fin 2) x D V := by
    by_cases hv : V = 0
    · rw [hv,u.zero,t.zero]
    exact cost _ x D V hv
  exact (u.wire (e ∘ x) 0 1 (by decide)).symm.trans
    (price.trans (t.wire x 0 1 (by decide)))

#print axioms n6CanonicalExtension
end Q484.Spectral
