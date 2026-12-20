import Q484.HeightFull.VectorComplex

namespace Q484.HeightFull
open Filter Topology

theorem vectorChordOrigin {G : Type*} [AddCommGroup G] (i : ℂ →+ G)
    (T : G → ℂ) (s r : ℂ → G) (p ζ : ℂ → ℂ) (w : ℂ)
    (transition : ∀ᶠ z in 𝓝[≠] (0 : ℂ), s z = r z + i (1 / p z))
    (translate : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      T (r z + s w - s (z+w) + i (1 / p z)) =
        T (r z + s w - s (z+w)) + 1 / p z)
    (pole : ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = ζ z - 1 / p z)
    (shift : AnalyticAt ℂ (fun z => ζ (z+w)) 0)
    (reg : AnalyticAt ℂ (fun z => T (r z + s w - s (z+w))) 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        F z = T (s z + s w - s (z+w)) + ζ (z+w) - ζ z - ζ w := by
  obtain ⟨f,hf,he⟩ := pole
  refine ⟨fun z => T (r z + s w - s (z+w)) + ζ (z+w) - f z - ζ w,
    ((reg.add shift).sub hf).sub analyticAt_const, ?_⟩
  filter_upwards [transition,translate,he] with z ht hi hz
  have h : s z + s w - s (z+w) = r z + s w - s (z+w) + i (1 / p z) := by
    rw [ht]
    abel
  rw [h,hi,hz]
  ring

#print axioms vectorChordOrigin
end Q484.HeightFull
