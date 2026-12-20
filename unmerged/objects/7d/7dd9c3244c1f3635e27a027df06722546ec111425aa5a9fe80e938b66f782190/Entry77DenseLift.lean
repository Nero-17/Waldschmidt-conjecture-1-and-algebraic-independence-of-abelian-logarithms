import Q484.Katz.Entry77BaseNorm

namespace Q484.Katz

theorem entry77DenseLift {Base F M L K : Type} [Field Base] [Field F] [Algebra Base F]
    [FiniteDimensional Base F] [NontriviallyNormedField M] [CompleteSpace M]
    [IsUltrametricDist M] [NormedField L] [NormedField K] [IsAlgClosed K]
    (ι : Base →+* M) (τ : F →+* L) (dense : DenseRange τ)
    (ρ : M →+* L) (σ : M →+* K)
    (nr : ∀ x, ‖ρ x‖ = ‖x‖) (ns : ∀ x, ‖σ x‖ = ‖x‖)
    (hr : ∀ x, ρ (ι x) = τ (algebraMap Base F x)) :
    ∃ f : L →+* K, (∀ x, ‖f x‖ = ‖x‖) ∧ ∀ x, f (ρ x) = σ x := by
  letI : Algebra M L := ρ.toAlgebra
  letI : NormedAlgebra M L := {
    norm_smul_le := by
      intro c x
      rw [Algebra.smul_def, norm_mul]
      exact le_of_eq (congrArg (· * ‖x‖) (nr c)) }
  letI : Algebra M K := σ.toAlgebra
  let b := Module.finBasis Base F
  let U := Submodule.span M (Set.range fun i => τ (b i))
  haveI : FiniteDimensional M U := Module.Finite.span_of_finite M (Set.finite_range _)
  have contained : Set.range τ ⊆ (U : Set L) := by
    rintro _ ⟨x, rfl⟩
    rw [← b.sum_repr x, map_sum]
    apply U.sum_mem
    intro i _
    rw [Algebra.smul_def, map_mul, ← hr]
    exact U.smul_mem (ι (b.repr x i)) (Submodule.subset_span ⟨i, rfl⟩)
  have all : ∀ x : L, x ∈ U := fun x =>
    closure_minimal contained U.isClosed_of_finiteDimensional (dense x)
  haveI : FiniteDimensional M L :=
    FiniteDimensional.of_surjective U.subtype (fun x => ⟨⟨x, all x⟩, rfl⟩)
  let f : L →ₐ[M] K := IsAlgClosed.lift
  refine ⟨f.toRingHom, ?_, fun x => f.commutes x⟩
  intro x
  rw [NormedAlgebra.norm_eq_spectralNorm M x]
  apply spectralNorm_unique_field_norm_ext (f := entry77Abs f.toRingHom)
  intro y
  change ‖f (algebraMap M L y)‖ = ‖y‖
  rw [f.commutes]
  exact ns y

#print axioms entry77DenseLift
end Q484.Katz
