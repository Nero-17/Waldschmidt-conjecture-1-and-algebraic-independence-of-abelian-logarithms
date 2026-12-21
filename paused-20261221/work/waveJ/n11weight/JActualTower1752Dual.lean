import JActualTower1752Blocks
namespace Q484.Curve
open Module

theorem tower1752Dual {F L : Type} {E G : Type*} [Field F] [Field L] [Algebra F L] [AddCommGroup E] [Module L E]
    [FiniteDimensional L E] [AddCommGroup G] (H : AddSubgroup G) (logMap : G →+ E)
    {J : Type*} [Fintype J] (B : J → Type*) [∀ j, Fintype (B j)] (r a : J → ℕ)
    (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (generic : AlgebraicIndependent F (fun s : Σ j, Fin (r j) × Fin (a j) =>
      M s.1 s.2.1 s.2.2))
    (D : J → Type*) [∀ j, AddCommGroup (D j)]
    (embed : (∀ i : Σ j, B j, D i.1) →+ H)
    (factorLog : ∀ j, D j →+ (Fin (a j) → L))
    (factorBasis : ∀ j, Fin (r j) → D j)
    (rows : ∀ j k, factorLog j (factorBasis j k) = M j k)
    (split : ∀ u j b, R j b (logMap (embed u).val) = factorLog j (u ⟨j,b⟩)) :
    (∑ j, Fintype.card (B j) * r j) ≤
      finrank L (Submodule.span L (logMap '' (H : Set G))) := by
  classical
  have existsDual : ∀ j, ∃ dual : Fin (r j) → (Fin (a j) → L) →ₗ[L] L,
      ∀ k l, dual k (M j l) = if l = k then 1 else 0 := by
    intro j
    have li : LinearIndependent L (fun i => M j i) := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      rw [Fintype.card_fin]
      change r j = Module.finrank L (Submodule.span L (Set.range fun i => M j i))
      exact (stackedRowDimension a r e M generic j).symm
    obtain ⟨p,hp⟩ := (Finsupp.linearCombination L (fun i => M j i)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr li)
    refine ⟨fun k => (Finsupp.lapply k).comp p, ?_⟩
    intro k l
    have he := DFunLike.congr_fun hp (Finsupp.single l (1 : L))
    change p (Finsupp.linearCombination L (fun i => M j i) (Finsupp.single l 1)) = _ at he
    simp only [Finsupp.linearCombination_single, one_smul, LinearMap.id_apply] at he
    change p (M j l) k = _
    rw [he, Finsupp.single_apply]
  choose dual pair using existsDual
  exact tower1752Blocks H logMap B r a R M dual pair D embed factorLog factorBasis rows split

#print axioms tower1752Dual
end Q484.Curve
