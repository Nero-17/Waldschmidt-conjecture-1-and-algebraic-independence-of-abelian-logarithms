import JActualAppNextTrace
namespace Q484.TraceFull
open NumberField Q484.Local Q484.Smooth Q484.AddChange Q484.Criterion
open scoped NumberField

variable {F I U V : Type} [Field F] [NumberField F]

theorem commonTraceLinearDenominator [Fintype I] [Fintype U] (M : I → Matrix U U F) :
    ∃ a : 𝓞 F, a ≠ 0 ∧ ∀ (J : Type) [Fintype J] (c : J → 𝓞 F) (i : J → I),
      ∃ z : 𝓞 F, algebraMap (𝓞 F) F a *
        (∑ j, algebraMap (𝓞 F) F (c j) * Matrix.trace (M (i j))) =
          algebraMap (𝓞 F) F z := by
  classical
  obtain ⟨a, ha, hp⟩ := allWeightedSamplePowers M
  have ht (i : I) : ∃ z : 𝓞 F, algebraMap (𝓞 F) F a * Matrix.trace (M i) =
      algebraMap (𝓞 F) F z := by
    obtain ⟨z, hz⟩ := (hp 1).2 U (fun _ => 1) (fun _ => i)
      (fun j _ => j) (fun j _ => j)
    exact ⟨z, by simpa [Matrix.trace, Matrix.diag_apply, Fin.prod_univ_one] using hz⟩
  refine ⟨a, ha, ?_⟩
  intro J inst c i
  choose z hz using fun j : J => ht (i j)
  refine ⟨∑ j, c j * z j, ?_⟩
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, ← hz j, mul_left_comm]

end Q484.TraceFull
