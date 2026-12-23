import JActualTower1840RankBoth
import JActualTower1814Cokernel
namespace Q484.Curve
open Module

theorem tower1844RankLift {F L : Type} {E G : Type*} [Field F] [Field L] [CharZero L] [Algebra F L] [AddCommGroup E] [Module L E]
    [FiniteDimensional L E] [AddCommGroup G] (H : AddSubgroup G) (logMap : G →+ E)
    {J : Type*} [Fintype J] (B : J → Type*) [∀ j, Fintype (B j)] (r a : J → ℕ)
    (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (generic : AlgebraicIndependent F (fun s : Σ j, Fin (r j) × Fin (a j) =>
      M s.1 s.2.1 s.2.2))
    (D : J → Type*) [∀ j, AddCommGroup (D j)]
    (embed : (∀ i : Σ j, B j, D i.1) →+ H) (back : H →+ (∀ i : Σ j, B j, D i.1))
    (n : ℕ) (hn : 0 < n) (comp : ∀ x, embed (back x) = n • x)
    {m : ℕ} (generators : (Fin m → ℤ) →+ H) (onto : Function.Surjective generators)
    (factorLog : ∀ j, D j →+ (Fin (a j) → L))
    (factorBasis : ∀ j, Fin (r j) → D j)
    (rows : ∀ j k, factorLog j (factorBasis j k) = M j k)
    (split : ∀ u j b, R j b (logMap (embed u).val) = factorLog j (u ⟨j,b⟩))
    (generate : ∀ j (y : D j), ∃ n : ℕ, 0 < n ∧ ∃ z : Fin (r j) → ℤ,
      n • y = ∑ k, z k • factorBasis j k) :
    (∀ y ∈ H, ∀ j b, R j b (logMap y) ∈ Submodule.span L (Set.range fun k => M j k)) ∧
    (∑ j, Fintype.card (B j) * r j) ≤
      finrank L (Submodule.span L (logMap '' (H : Set G))) := by
  letI : Finite (H ⧸ embed.range) := tower1814Cokernel embed back n hn comp generators onto
  exact tower1840RankBoth H logMap B r a R M e generic D embed factorLog factorBasis rows split generate

#print axioms tower1844RankLift
end Q484.Curve
