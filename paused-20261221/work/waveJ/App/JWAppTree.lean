import JTAppTree

namespace Q484.Crystal.NeroFirstCopy
open scoped Classical

/-- A root label and oriented increments determine every label.
The root is supplied explicitly, so no label is requested on an empty tree. -/
def parentIncrementEmbedding25 {V A : Type} [Fintype V] [DecidableEq V]
    [AddGroup A] (parent : V → V) (root : V) (depth : V → ℕ)
    (hd : ∀ v, v ≠ root → depth (parent v) < depth v) :
    (V → A) ↪ A × (↥(Finset.univ.erase root) → A) where
  toFun f := (f root, fun k => f k.val - f (parent k.val))
  inj' := by
    intro f g h
    have hr : f root = g root := congrArg Prod.fst h
    have he : ∀ k : ↥(Finset.univ.erase root),
        f k.val - f (parent k.val) = g k.val - g (parent k.val) :=
      fun k => congrFun (congrArg Prod.snd h) k
    funext v
    induction v using WellFounded.induction (measure depth).wf with
    | h v ih =>
      by_cases hv : v = root
      · subst v
        exact hr
      · have hk : f v - f (parent v) = g v - g (parent v) :=
          he ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩
        rw [ih (parent v) (hd v hv)] at hk
        simpa only [sub_add_cancel] using congrArg (fun a => a + g (parent v)) hk

theorem parentIncrementCard25 {V A : Type} [Fintype V] [DecidableEq V]
    [AddGroup A] [Fintype A] (parent : V → V) (root : V) (depth : V → ℕ)
    (hd : ∀ v, v ≠ root → depth (parent v) < depth v) :
    Fintype.card (V → A) ≤ Fintype.card A *
      Fintype.card A ^ (Finset.univ.erase root).card := by
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe] using
    Fintype.card_le_of_injective (parentIncrementEmbedding25 (A := A) parent root depth hd)
      (parentIncrementEmbedding25 (A := A) parent root depth hd).injective

theorem emptyTreeLabelUnique25 {V A : Type} [IsEmpty V] (f g : V → A) : f = g := by
  funext v
  exact isEmptyElim v

theorem singletonTreeLabel25 {V A : Type} [Subsingleton V] (root : V)
    (f : V → A) : f = fun _ => f root := by
  funext v
  exact congrArg f (Subsingleton.elim v root)

end Q484.Crystal.NeroFirstCopy
