import JActualTower1802Isogeny
namespace Q484.Curve
open Module

theorem recovery158Cond {L E G : Type*} [Field L] [CharZero L] [AddCommGroup E] [Module L E]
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
    (split : ∀ u j b, R j b (logMap (embed u).val) = factorLog j (u ⟨j,b⟩))
    [Finite (H ⧸ embed.range)] :
    (∀ y : H, ∃ n : ℕ, 0 < n ∧ ∃ u, embed u = n • y) ∧
    Submodule.span L (Set.range fun u => logMap (embed u).val) =
      Submodule.span L (logMap '' (H : Set G)) ∧
    (∀ j b, Submodule.map (R j b) (Submodule.span L (logMap '' (H : Set G))) =
      Submodule.span L (Set.range (factorLog j))) ∧
    (∀ j b, Submodule.span L (Set.range (M j)) ≤
      Submodule.map (R j b) (Submodule.span L (logMap '' (H : Set G)))) ∧
    (∑ j, Fintype.card (B j) * r j) ≤
      finrank L (Submodule.span L (Set.range fun u => logMap (embed u).val)) := by
  classical
  have he := tower1802Isogeny (L := L) H logMap embed
  have common (j : J) (b : B j) :
      Submodule.map (R j b) (Submodule.span L (logMap '' (H : Set G))) =
        Submodule.span L (Set.range (factorLog j)) := by
    rw [← he, Submodule.map_span]
    apply congrArg (Submodule.span L)
    ext z
    constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      exact ⟨u ⟨j,b⟩,(split u j b).symm⟩
    · rintro ⟨x,rfl⟩
      let u : ∀ i : Σ j, B j, D i.1 := Pi.single (Sigma.mk j b : Σ j, B j) x
      refine ⟨_,⟨u,rfl⟩,?_⟩
      rw [split]
      simp [u]
  refine ⟨?_,he,common,?_,?_⟩
  · intro y
    refine ⟨Nat.card (H ⧸ embed.range), Nat.card_pos, ?_⟩
    change Nat.card (H ⧸ embed.range) • y ∈ embed.range
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' embed.range (Nat.card (H ⧸ embed.range) • y) = 0
    rw [map_nsmul]
    exact card_nsmul_eq_zero'
  · intro j b
    rw [common]
    apply Submodule.span_mono
    rintro _ ⟨k,rfl⟩
    exact ⟨factorBasis j k,rows j k⟩
  · rw [he]
    exact tower1752Blocks H logMap B r a R M dual paired D embed factorLog factorBasis rows split

#print axioms recovery158Cond
end Q484.Curve
