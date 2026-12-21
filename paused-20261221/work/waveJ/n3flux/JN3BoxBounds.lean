import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

namespace Q484.N3Flux

/-- Every coordinate of a common grid retains all nodes, even for a
polynomial attaining the prescribed degree bound. -/
theorem commonGridCoordinateBounds {V F : Type*} [DecidableEq F]
    {size bound : ℕ} (grid : V → Fin size → F)
    (hinj : ∀ v, Function.Injective (grid v)) (hsize : bound < size) :
    ∀ v, (Finset.univ.image (grid v)).card = size ∧
      ∀ degree : ℕ, degree ≤ bound → degree < (Finset.univ.image (grid v)).card := by
  intro v
  have hc : (Finset.univ.image (grid v)).card = size := by
    rw [Finset.card_image_of_injective _ (hinj v), Finset.card_univ, Fintype.card_fin]
  exact ⟨hc, fun degree hd => by rw [hc]; exact lt_of_le_of_lt hd hsize⟩

/-- Distinct coordinates give distinct evaluations on the same node labels. -/
theorem commonGridLabelInjective {V F : Type*} {size : ℕ}
    (grid : V → Fin size → F) (hinj : ∀ v, Function.Injective (grid v)) :
    Function.Injective (fun label : V → Fin size => fun v => grid v (label v)) := by
  intro a b hab
  funext v
  exact hinj v (congrFun hab v)

end Q484.N3Flux
