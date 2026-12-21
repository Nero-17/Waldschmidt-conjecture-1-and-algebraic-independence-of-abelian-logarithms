import JActualTower1728Points
namespace Q484.Curve
open Module

theorem tower1752Blocks {L E G : Type*} [Field L] [AddCommGroup E] [Module L E]
    [FiniteDimensional L E] [AddCommGroup G] (H : AddSubgroup G) (logMap : G →+ E)
    {J : Type*} [Fintype J] (B : J → Type*) [∀ j, Fintype (B j)] (r a : J → ℕ)
    (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (dual : ∀ j, Fin (r j) → (Fin (a j) → L) →ₗ[L] L)
    (paired : ∀ j k l, dual j k (M j l) = if l = k then 1 else 0)
    (D : J → Type*) [∀ j, AddCommGroup (D j)]
    (embed : (∀ i : Σ j, B j, D i.1) →+ H)
    (factorLog : ∀ j, D j →+ (Fin (a j) → L))
    (factorBasis : ∀ j, Fin (r j) → D j)
    (rows : ∀ j k, factorLog j (factorBasis j k) = M j k)
    (split : ∀ u j b, R j b (logMap (embed u).val) = factorLog j (u ⟨j,b⟩)) :
    (∑ j, Fintype.card (B j) * r j) ≤
      finrank L (Submodule.span L (logMap '' (H : Set G))) := by
  classical
  let single : ∀ j, B j → Fin (r j) → (∀ i : Σ j, B j, D i.1) :=
    fun j b k => Pi.single (Sigma.mk j b : Σ j, B j) (factorBasis j k)
  refine tower1728Points H logMap B r a R M dual paired
    (fun j b k => embed (single j b k)) ?_ ?_
  · intro j b k
    rw [split]
    simpa only [single, Pi.single_eq_same] using rows j k
  · intro j b j' b' k ne
    rw [split]
    simp only [single, Pi.single_eq_of_ne ne, map_zero]

#print axioms tower1752Blocks
end Q484.Curve
