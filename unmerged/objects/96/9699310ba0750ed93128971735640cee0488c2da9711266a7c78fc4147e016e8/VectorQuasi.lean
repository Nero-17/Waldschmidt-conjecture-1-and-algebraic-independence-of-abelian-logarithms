import Q484.HeightFull.VectorVertical
import Q484.HeightFull.VectorComplex
namespace Q484.HeightFull
open Q484.Crystal Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open scoped CategoryTheory.MonObj PeriodPair
set_option maxHeartbeats 1400000

theorem vectorQuasi {K : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (expV : (ℂ × ℂ) →+ E.ambientPoints ℂ)
    (kernel : ∀ t : ℂ, expV (0,t) = E.ambientKernel ℂ (fun _ => t))
    (L : PeriodPair) (η ζ : ℂ → ℂ)
    (period : ∀ w ∈ L.lattice, expV (w,η w) = 0)
    (quasi : ∀ w ∈ L.lattice, ∀ z ∉ L.lattice, ζ (z+w) = ζ z + η w)
    (lift : ℂ → E.ambientPoints ℂ)
    (same : ∀ z ∉ L.lattice, E.project _ (expV (z,0)) = E.project _ (lift z))
    (section_eq : ∀ z ∉ L.lattice, ∀ u ∉ L.lattice,
      E.project _ (lift z) = E.project _ (lift u) → lift z = lift u)
    (d : Fin E.degree) (B : ℂ → ℂ → ℂ)
    (pull : ∀ z ∉ L.lattice, ∀ t, B z t = vectorAt E (expV (z,t)) (lift z) d) :
    ∀ w ∈ L.lattice, ∀ z ∉ L.lattice, B (z+w) 0 + ζ (z+w) = B z 0 + ζ z := by
  intro w hw z hz
  have hu : z+w ∉ L.lattice := fun h => hz (by simpa using L.lattice.sub_mem h hw)
  have hp : expV (z+w,η w) = expV (z,0) := by
    rw [show (z+w,η w) = (z,0) + (w,η w) by simp, map_add, period w hw, add_zero]
  have hv := vectorVertical E expV kernel (↑L.lattice : Set ℂ)ᶜ lift same d B pull
  have he : E.project _ (expV (z+w,η w)) = E.project _ (expV (z+w,0)) := by
    rw [show (z+w,η w) = (z+w,0) + (0,η w) by simp, map_add, kernel, map_add]
    simp
  have hs := section_eq (z+w) hu z hz (by rw [← same _ hu, ← same _ hz, ← he, hp])
  have hb : B (z+w) (η w) = B z 0 := by
    rw [pull _ hu, pull _ hz, hp, hs]
  rw [hv _ hu] at hb
  rw [quasi w hw z hz, ← hb]
  ring

#print axioms vectorQuasi
end Q484.HeightFull
