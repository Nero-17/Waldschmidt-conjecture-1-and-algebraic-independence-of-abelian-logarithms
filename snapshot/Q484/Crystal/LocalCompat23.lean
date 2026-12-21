import Q484.Crystal.LocalReceive23

namespace Q484.Crystal.NeroFirstCopy
open Q484.Division NumberField IsDedekindDomain
open scoped Classical NumberField

theorem localCompat23 {F E K : Type} [Field F] [Field E] [NumberField E]
    [Algebra F E] [NormedField K] [IsUltrametricDist K]
    (T : Type) [Field T] [NumberField T] [Algebra E T] [Algebra F T]
    [IsScalarTower F E T] (p : ℕ) [hp : Fact p.Prime]
    (σ : F →+* K) (τ : E →+* K) (ext : ∀ x, τ (algebraMap F E x) = σ x)
    (hπ : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    letI := markedPlace_isMaximal τ hp.out hπ
    letI := markedPlace_liesOver τ hp.out hπ
    ∃ ρ : ∀ v, fixedUniqueClosure τ →+* receiveField T p (markedPlace τ) v,
      (∀ v y, ρ v (fixedUniqueClosureMap τ y) =
        algebraMap T (receiveField T p (markedPlace τ) v) (algebraMap E T y)) ∧
      ∀ x : F, ∃ z : fixedUniqueClosure τ, (z : K) = σ x ∧
        z = fixedUniqueClosureMap τ (algebraMap F E x) ∧
        ∀ v, ρ v z = algebraMap T (receiveField T p (markedPlace τ) v)
          (algebraMap F T x) := by
  letI := markedPlace_isMaximal τ hp.out hπ
  letI := markedPlace_liesOver τ hp.out hπ
  have hl : ∀ v, ∃ ρ : fixedUniqueClosure τ →+* receiveField T p (markedPlace τ) v,
      ∀ y, ρ (fixedUniqueClosureMap τ y) =
        algebraMap T (receiveField T p (markedPlace τ) v) (algebraMap E T y) :=
    localReceive23 T p τ hπ
  choose ρ h using hl
  refine ⟨ρ, h, fun x => ⟨fixedUniqueClosureMap τ (algebraMap F E x), ?_, rfl, ?_⟩⟩
  · exact ext x
  · intro v
    rw [h, ← IsScalarTower.algebraMap_apply F E T]

#print axioms localCompat23
end Q484.Crystal.NeroFirstCopy
