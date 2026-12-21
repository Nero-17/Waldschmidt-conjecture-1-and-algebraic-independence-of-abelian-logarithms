import JActualTower1840RankBoth
import JActualTower1814Cokernel
namespace Q484.Curve
open Module

theorem tower1844RankRows {F L : Type} {E G : Type*} [Field F] [Field L] [CharZero L] [Algebra F L] [AddCommGroup E] [Module L E]
    [FiniteDimensional L E] [AddCommGroup G] (H : AddSubgroup G) (logMap : G →+ E)
    {J : Type*} [Fintype J] (B : J → Type*) [∀ j, Fintype (B j)] (r a : J → ℕ)
    (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (D : J → Type*) [∀ j, AddCommGroup (D j)]
    (embed : (∀ i : Σ j, B j, D i.1) →+ H) [Finite (H ⧸ embed.range)]
    (factorLog : ∀ j, D j →+ (Fin (a j) → L))
    (factorBasis : ∀ j, Fin (r j) → D j)
    {I : Type*} (tuple : I → L) (htuple : AlgebraicIndependent F tuple)
    (pick : (Σ j, Fin (r j) × Fin (a j)) ↪ I)
    (coords : ∀ j k p, factorLog j (factorBasis j k) p = tuple (pick ⟨j,k,p⟩))
    (split : ∀ u j b, R j b (logMap (embed u).val) = factorLog j (u ⟨j,b⟩))
    (generate : ∀ j (y : D j), ∃ n : ℕ, 0 < n ∧ ∃ z : Fin (r j) → ℤ,
      n • y = ∑ k, z k • factorBasis j k) :
    (∀ y ∈ H, ∀ j b, R j b (logMap y) ∈ Submodule.span L (Set.range fun k => factorLog j (factorBasis j k))) ∧
    (∑ j, Fintype.card (B j) * r j) ≤
      finrank L (Submodule.span L (logMap '' (H : Set G))) := by
  let M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L :=
    fun j => Matrix.of fun k p => factorLog j (factorBasis j k) p
  have generic : AlgebraicIndependent F
      (fun z : Σ j, Fin (r j) × Fin (a j) => M z.1 z.2.1 z.2.2) := by
    have heq : (fun z : Σ j, Fin (r j) × Fin (a j) => M z.1 z.2.1 z.2.2) = tuple ∘ pick :=
      funext fun z => coords z.1 z.2.1 z.2.2
    rw [heq]
    exact htuple.comp pick pick.injective
  exact tower1840RankBoth H logMap B r a R M e generic D embed factorLog factorBasis
    (fun _ _ => rfl) split generate

#print axioms tower1844RankRows
end Q484.Curve
