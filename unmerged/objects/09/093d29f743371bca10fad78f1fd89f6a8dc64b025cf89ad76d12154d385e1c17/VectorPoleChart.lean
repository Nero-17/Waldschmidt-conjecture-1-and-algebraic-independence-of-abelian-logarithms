import Q484.HeightFull.VectorInverse

namespace Q484.HeightFull
open Q484.Geometry Q484.AddSection Filter Topology
open scoped CategoryTheory.MonObj

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A)

theorem vectorPoleChart (u standard origin : ℂ → E.ambientPoints ℂ)
    (d : Fin E.degree) (B : ℂ → ℂ → ℂ) (s : ℂ → ℂ)
    (lift : ∀ᶠ z in 𝓝[≠] (0 : ℂ), E.project _ (u z) = E.project _ (standard z))
    (overlap : ∀ᶠ z in 𝓝[≠] (0 : ℂ), E.project _ (standard z) = E.project _ (origin z))
    (eval : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B z 0 = vectorAt E (u z) (standard z) d)
    (transition : ∀ᶠ z in 𝓝[≠] (0 : ℂ), vectorAt E (standard z) (origin z) d = 1 / s z)
    (reg : AnalyticAt ℂ (fun z => vectorAt E (u z) (origin z) d) 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = B z 0 + 1 / s z := by
  refine ⟨_,reg,?_⟩
  filter_upwards [lift,overlap,eval,transition] with z hl ho he ht
  have h : vectorAt E (u z) (origin z) =
      vectorAt E (u z) (standard z) + vectorAt E (standard z) (origin z) := by
    apply vectorAt_unique
    rw [map_add,vectorAt_spec E _ _ hl,vectorAt_spec E _ _ ho]
    abel
  rw [he,← ht]
  exact congrFun h d

#print axioms vectorPoleChart
end Q484.HeightFull
