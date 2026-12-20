import Q484.HeightFull.N6FluxExtension
import Q484.Spectral.InjectivePlacementN6

namespace Q484.Spectral
open scoped Classical

theorem n6ExtensionInjective {T U : ImageTarget}
    (t : PositivePlacementData T) (u : PositivePlacementData U) (e : T.Y ↪ U.Y)
    (preserve : ∀ (S : Type) [Fintype S] (q : S → T.Y), Function.Injective q →
      ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
        V ≠ 0 → U.cost S (e ∘ q) D V = T.cost S q D V)
    (I : Type) [Fintype I] (q : I → T.Y)
    (D : I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) (hv : V ≠ 0) :
    U.cost I (e ∘ q) D V = T.cost I q D V := by
  classical
  let x : Set.range q → T.Y := Subtype.val
  let f : I → Set.range q := Set.rangeFactorization q
  cases subsingleton_or_nontrivial (Set.range q) with
  | inl h =>
    cases isEmpty_or_nonempty I with
    | inl hi => exact preserve I q (fun a => isEmptyElim a) D V hv
    | inr hi =>
      obtain ⟨a⟩ := hi
      have eq : q = fun _ => q a := funext fun i => congrArg x (h.elim (f i) (f a))
      rw [eq]
      exact (u.collapse I (e (q a)) D V hv).trans (t.collapse I (q a) D V hv).symm
  | inr h =>
    letI : Nontrivial (Set.range q) := h
    refine (u.group _ (e ∘ x) I f D V hv).trans (Eq.trans ?_ (t.group _ x I f D V hv).symm)
    have allV : ∀ (A : Set.range q → Type) (fin : ∀ i, Fintype (A i))
        (W : (∀ i, A i) → ℂ),
        @ImageTarget.cost U _ _ (e ∘ x) A fin W =
          @ImageTarget.cost T _ _ x A fin W := by
      intro A fin W
      by_cases hz : W = 0
      · subst W
        exact (@u.zero _ _ _ A fin).trans (@t.zero _ _ _ A fin).symm
      exact @preserve _ _ x Subtype.val_injective A fin W hz
    exact allV _ _ _

#print axioms n6ExtensionInjective
end Q484.Spectral
