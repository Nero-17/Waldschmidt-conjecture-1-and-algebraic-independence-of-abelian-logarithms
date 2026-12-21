import JWAppTree
namespace Q484.Crystal.NeroFirstCopy
open scoped Classical

theorem parentConstant25 {V A : Type} [Fintype V] [DecidableEq V]
    (parent : V → V) (root : V) (depth : V → ℕ)
    (hd : ∀ v, v ≠ root → depth (parent v) < depth v)
    (f : V → A) (a : A) (hr : f root = a)
    (he : ∀ k ∈ Finset.univ.erase root, f k = f (parent k)) :
    f = fun _ => a := by
  funext v
  induction v using WellFounded.induction (measure depth).wf with
  | h v ih =>
    by_cases hv : v = root
    · subst v
      exact hr
    · exact (he v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)).trans
        (ih (parent v) (hd v hv))

theorem parentZeroIncrement25 {V A : Type} [Fintype V] [DecidableEq V]
    [AddGroup A] (parent : V → V) (root : V) (depth : V → ℕ)
    (hd : ∀ v, v ≠ root → depth (parent v) < depth v) (f : V → A) (a : A) :
    parentIncrementEmbedding25 parent root depth hd f = (a, fun _ => 0) ↔
      f = fun _ => a := by
  have hc : parentIncrementEmbedding25 parent root depth hd (fun _ => a) =
      (a, fun _ => 0) := by
    apply Prod.ext
    · rfl
    · funext k
      change a - a = 0
      exact sub_self a
  rw [← hc]
  exact (parentIncrementEmbedding25 (A := A) parent root depth hd).injective.eq_iff

theorem parentNetworkIndicator25 {V A : Type} [Fintype V] [DecidableEq V]
    (parent : V → V) (root : V) (depth : V → ℕ)
    (hd : ∀ v, v ≠ root → depth (parent v) < depth v) (f : V → A) :
    (∏ k ∈ Finset.univ.erase root,
      if f k = f (parent k) then (1 : ℂ) else 0) =
      if f = (fun _ => f root) then (1 : ℂ) else 0 := by
  by_cases h : f = (fun _ => f root)
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro k _
    exact if_pos ((congrFun h k).trans (congrFun h (parent k)).symm)
  · rw [if_neg h]
    have hn : ¬ ∀ k ∈ Finset.univ.erase root, f k = f (parent k) :=
      fun he => h (parentConstant25 parent root depth hd f (f root) rfl he)
    push_neg at hn
    obtain ⟨k, hk, hne⟩ := hn
    exact Finset.prod_eq_zero hk (if_neg hne)
end Q484.Crystal.NeroFirstCopy
