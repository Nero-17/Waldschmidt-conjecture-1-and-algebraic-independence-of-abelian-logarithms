import JResumeTraceGlobal
namespace Q484.TraceFull
open NumberField Q484.Local Q484.Smooth Q484.AddChange Q484.Criterion
open scoped NumberField

variable {F I U V : Type} [Field F] [NumberField F]

theorem allWeightedSamplePowers [Fintype I] [Fintype U] [Fintype V]
    (M : I → Matrix U V F) :
    ∃ a : 𝓞 F, a ≠ 0 ∧ ∀ t : ℕ, a ^ t ≠ 0 ∧
      ∀ (J : Type) [Fintype J] (c : J → 𝓞 F) (i : J → I)
        (r : J → Fin t → U) (s : J → Fin t → V),
      ∃ z : 𝓞 F, algebraMap (𝓞 F) F (a ^ t) *
        (∑ j, algebraMap (𝓞 F) F (c j) * ∏ k, M (i j) (r j k) (s j k)) =
          algebraMap (𝓞 F) F z := by
  classical
  obtain ⟨a, ha, hp⟩ := allSamplePowers M
  refine ⟨a, ha, fun t => ⟨(hp t).1, ?_⟩⟩
  intro J inst c i r s
  choose z hz using fun j : J => (hp t).2 (i j) (r j) (s j)
  refine ⟨∑ j, c j * z j, ?_⟩
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, ← hz j, mul_left_comm]

end Q484.TraceFull
