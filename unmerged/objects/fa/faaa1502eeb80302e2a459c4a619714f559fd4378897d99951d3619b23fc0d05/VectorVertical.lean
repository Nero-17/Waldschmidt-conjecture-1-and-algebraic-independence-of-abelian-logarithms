import Q484.HeightFull.VectorSection
namespace Q484.HeightFull
open Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1200000

theorem vectorVertical {K : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (expV : (ℂ × ℂ) →+ E.ambientPoints ℂ)
    (kernel : ∀ t : ℂ, expV (0,t) = E.ambientKernel ℂ (fun _ => t))
    (D : Set ℂ) (lift : ℂ → E.ambientPoints ℂ)
    (same : ∀ z ∈ D, E.project _ (expV (z,0)) = E.project _ (lift z))
    (d : Fin E.degree) (B : ℂ → ℂ → ℂ)
    (pull : ∀ z ∈ D, ∀ t, B z t = vectorAt E (expV (z,t)) (lift z) d) :
    ∀ z ∈ D, ∀ t, B z t = B z 0 + t := by
  intro z hz t
  have he : expV (z,t) = expV (z,0) + E.ambientKernel ℂ (fun _ => t) := by
    rw [← kernel, ← map_add]
    simp
  have hv : vectorAt E (expV (z,t)) (lift z) =
      vectorAt E (expV (z,0)) (lift z) + (fun _ => t) := by
    apply vectorAt_unique
    rw [map_add, vectorAt_spec E _ _ (same z hz), he, sub_add_eq_add_sub]
  rw [pull z hz t, pull z hz 0, hv]
  rfl

#print axioms vectorVertical
end Q484.HeightFull
