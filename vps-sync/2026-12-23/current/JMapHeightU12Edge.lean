import Mathlib
namespace Q484.OneEquation
open Filter

theorem u12Edge {I J : Type} [Fintype I] [Nonempty I]
    (edge : ℕ → I → ℕ) (layer : ℕ → J) (admissible : J → I → ℕ → Prop)
    (mono : ∀ j i, Monotone (fun n => admissible j i n))
    (tests : ∀ i, ∀ᶠ n in atTop, admissible (layer n) i (edge n i)) :
    ∃ side : ℕ → ℕ, (∀ n, ∃ i, side n = edge n i) ∧
      (∀ n i, edge n i ≤ side n) ∧
      (∀ n b, (∀ i, edge n i ≤ b) → side n ≤ b) ∧
      ∀ᶠ n in atTop, ∀ i, admissible (layer n) i (side n) := by
  classical
  have hm (n : ℕ) : ∃ i, ∀ j, edge n j ≤ edge n i := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (edge n) Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩
  choose i hi using hm
  refine ⟨fun n => edge n (i n),fun n => ⟨i n,rfl⟩,hi,fun n _ h => h (i n),?_⟩
  filter_upwards [Filter.eventually_all.mpr tests] with n hn
  exact fun j => (mono _ _ (hi n j)) (hn j)
end Q484.OneEquation
