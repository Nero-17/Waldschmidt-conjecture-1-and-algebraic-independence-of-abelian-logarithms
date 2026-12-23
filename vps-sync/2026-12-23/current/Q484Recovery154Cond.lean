import Q484.Curve.StackedGraph
import JActualTower1728Points

namespace Q484.Curve
open Module

theorem recovery154Dual {F L J : Type*} [Field F] [Field L] [Algebra F L] [Finite J]
    (r a : J → ℕ) (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (generic : AlgebraicIndependent F (fun s : Σ j, Fin (r j) × Fin (a j) =>
      M s.1 s.2.1 s.2.2)) :
    ∃ dual : ∀ j, Fin (r j) → (Fin (a j) → L) →ₗ[L] L,
      ∀ j k l, dual j k (M j l) = if l = k then 1 else 0 := by
  classical
  have li (j : J) : LinearIndependent L (fun l => M j l) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
    exact (stackedRowDimension a r e M generic j).symm
  choose inv hinv using fun j => (Finsupp.linearCombination L (fun l => M j l)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (li j))
  refine ⟨fun j k => (Finsupp.lapply k).comp (inv j), ?_⟩
  intro j k l
  have h := DFunLike.congr_fun (hinv j) (Finsupp.single l (1 : L))
  simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
    LinearMap.id_apply] at h
  change inv j (M j l) k = _
  rw [h, Finsupp.single_apply]

theorem recovery154Points {F L E G : Type*} [Field F] [Field L] [Algebra F L]
    [AddCommGroup E] [Module L E] [FiniteDimensional L E] [AddCommGroup G]
    (H : AddSubgroup G) (logMap : G →+ E)
    {J : Type*} [Fintype J] (B : J → Type*) [∀ j, Fintype (B j)] (r a : J → ℕ)
    (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (generic : AlgebraicIndependent F (fun s : Σ j, Fin (r j) × Fin (a j) =>
      M s.1 s.2.1 s.2.2))
    (points : ∀ j, B j → Fin (r j) → H)
    (same : ∀ j b k, R j b (logMap (points j b k).val) = M j k)
    (other : ∀ j b j' b' k, (Sigma.mk j b : Σ i, B i) ≠ ⟨j',b'⟩ →
      R j b (logMap (points j' b' k).val) = 0) :
    (∑ j, Fintype.card (B j) * r j) ≤
      finrank L (Submodule.span L (logMap '' (H : Set G))) := by
  obtain ⟨dual,paired⟩ := recovery154Dual r a e M generic
  exact tower1728Points H logMap B r a R M dual paired points same other

end Q484.Curve
