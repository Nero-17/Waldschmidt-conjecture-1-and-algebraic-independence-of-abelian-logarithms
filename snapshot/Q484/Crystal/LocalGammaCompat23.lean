import Q484.Crystal.LocalReceive23
import Q484.MixedSlots.ThreeGridReceiveShearsN6

namespace Q484.Crystal.NeroFirstCopy
open Q484.Division NumberField IsDedekindDomain MvPolynomial

theorem localGammaCompat23 {L K : Type} [Field L] [NumberField L]
    [NormedField K] [IsUltrametricDist K]
    (F : Type) [Field F] [NumberField F] [Algebra L F]
    (p : ℕ) [hp : Fact p.Prime]
    (τ : L →+* K) (hπ : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {I J : Type} [Fintype I] [Fintype J] {d : ℕ} (e : Coord I J ≃ Fin d)
    (Γ₀ : Label I J × Fin 5 → fixedUniqueClosure τ)
    (same : Label I J → Label I J → Prop)
    (hs : ∀ l l', same l l' → ∀ i, Γ₀ (l,i) = Γ₀ (l',i)) :
    letI := markedPlace_isMaximal τ hp.out hπ
    letI := markedPlace_liesOver τ hp.out hπ
    ∀ v : ↥(primesOverFinset (markedPlace τ) (𝓞 F)),
      ∃ ρ : fixedUniqueClosure τ →+* receiveField F p (markedPlace τ) v,
        (∀ x, ρ (fixedUniqueClosureMap τ x) = algebraMap F _ (algebraMap L F x)) ∧
        (∀ l l', same l l' → ∀ i, ρ (Γ₀ (l,i)) = ρ (Γ₀ (l',i))) ∧
        receiveMatrix e 1 (fun l => fiveShears (fun i => ρ (Γ₀ (l,i)))) =
          (receiveMatrix e 1 (fun l => fiveShears (fun i => Γ₀ (l,i)))).map ρ := by
  letI := markedPlace_isMaximal τ hp.out hπ
  letI := markedPlace_liesOver τ hp.out hπ
  intro v
  obtain ⟨ρ, hρ⟩ := localReceive23 F p τ hπ v
  refine ⟨ρ, hρ, fun l l' h i => congrArg ρ (hs l l' h i), ?_⟩
  have eq : eval₂Hom (ρ.comp (fixedUniqueClosureMap τ)) (fun j => ρ (Γ₀ j)) =
      ρ.comp (eval₂Hom (fixedUniqueClosureMap τ) Γ₀) := by ext <;> simp
  rw [← receiveShears_map L e (ρ.comp (fixedUniqueClosureMap τ)) (fun j => ρ (Γ₀ j)),
      ← receiveShears_map L e (fixedUniqueClosureMap τ) Γ₀, eq]
  rfl

#print axioms localGammaCompat23
end Q484.Crystal.NeroFirstCopy
