import Q484.AddSection.Vector
import Q484.HeightFull.VectorComplex

namespace Q484.HeightFull
open Q484.Geometry Q484.AddSection Q484.Crystal
open scoped CategoryTheory.MonObj

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A)

theorem vectorInverse (L : PeriodPair) (expV : (ℂ × ℂ) →+ E.ambientPoints ℂ)
    (s : ℂ → E.ambientPoints ℂ)
    (lift : ∀ z ∉ L.lattice, E.project _ (expV (z,0)) = E.project _ (s z))
    (odd : ∀ z ∉ L.lattice, s (-z) = -s z)
    (d : Fin E.degree) (B : ℂ → ℂ → ℂ)
    (eval : ∀ z ∉ L.lattice, B z 0 = vectorAt E (expV (z,0)) (s z) d)
    (z : ℂ) (hz : z ∉ L.lattice) : B (-z) 0 = -B z 0 := by
  have hn : -z ∉ L.lattice := by simpa using hz
  have he : expV (-z,0) = -expV (z,0) := by
    rw [← map_neg]
    simp
  rw [eval _ hn,eval _ hz,he,odd z hz]
  have hv : vectorAt E (-expV (z,0)) (-s z) = -vectorAt E (expV (z,0)) (s z) := by
    apply vectorAt_unique
    rw [map_neg,vectorAt_spec E _ _ (lift z hz)]
    abel
  rw [hv]
  rfl

#print axioms vectorInverse
end Q484.HeightFull
