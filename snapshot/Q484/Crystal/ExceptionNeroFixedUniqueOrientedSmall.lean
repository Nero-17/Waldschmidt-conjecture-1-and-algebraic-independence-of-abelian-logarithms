import Q484.Division.MarkedAbove

namespace Q484.Crystal.NeroFirstCopy
open NumberField Q484.Division IsDedekindDomain

theorem fixedUniqueOrientedSmall {L E I : Type} [Field L] [NumberField L]
    [Field E] [Algebra L E] [Fintype I] [Fact (Nat.Prime 3)]
    (Γ : I → E) (hΓ : ∀ i, IsAlgebraic L (Γ i))
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(3 : ℤ)})] :
    ∃ M : IntermediateField L E, NumberField M ∧
      ∃ γ : I → M, (∀ i, algebraMap M E (γ i) = Γ i) ∧
        ∀ (K : Type) [Field K] [NumberField K] [Algebra L K] (j : M →ₐ[L] K),
          ∃ ρ : ∀ v : ↥(primesOverFinset v₀ (𝓞 K)), M →+* receiveField K 3 v₀ v,
            (∀ v x, ρ v (algebraMap L M x) =
              algebraMap K (receiveField K 3 v₀ v) (algebraMap L K x)) ∧
            ∀ v i, ρ v (γ i) = algebraMap K (receiveField K 3 v₀ v) (j (γ i)) := by
  classical
  let S := Finset.univ.image Γ
  let M := IntermediateField.adjoin L (S : Set E)
  letI : FiniteDimensional L M := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show x ∈ S from hx)
    exact (hΓ i).isIntegral
  let γ : I → M := fun i => ⟨Γ i, IntermediateField.subset_adjoin L (S : Set E)
    (show Γ i ∈ S from Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩
  refine ⟨M, NumberField.of_module_finite L M, γ, fun _ => rfl, ?_⟩
  intro K _ _ _ j
  refine ⟨fun v => (algebraMap K (receiveField K 3 v₀ v)).comp j.toRingHom,
    ?_, fun _ _ => rfl⟩
  intro v x
  exact congrArg (algebraMap K (receiveField K 3 v₀ v)) (j.commutes x)

#print axioms fixedUniqueOrientedSmall
end Q484.Crystal.NeroFirstCopy
