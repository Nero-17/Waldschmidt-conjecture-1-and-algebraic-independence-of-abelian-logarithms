import Q484.HeightFull.VectorFill
import Q484.HeightFull.VectorPeriodic
namespace Q484.HeightFull
open Filter
open scoped Topology PeriodPair

theorem vectorNormalize (L : PeriodPair) (B : ℂ → ℂ → ℂ) (ζ s b g : ℂ → ℂ)
    (vertical : ∀ z ∉ L.lattice, ∀ t, B z t = B z 0 + t)
    (inv : ∀ z ∉ L.lattice, B (-z) 0 = -B z 0)
    (oddζ : ∀ z ∉ L.lattice, ζ (-z) = -ζ z)
    (hd : ∀ z ∉ L.lattice, DifferentiableAt ℂ (fun w => B w 0) z)
    (hζ : ∀ z ∉ L.lattice, DifferentiableAt ℂ ζ z)
    (per : ∀ w ∈ L.lattice, ∀ z ∉ L.lattice, B (z+w) 0 + ζ (z+w) = B z 0 + ζ z)
    (hb : DifferentiableAt ℂ b 0) (hg : DifferentiableAt ℂ g 0)
    (eb : (fun z => B z 0 + 1 / s z) =ᶠ[𝓝[≠] 0] b)
    (eg : (fun z => ζ z - 1 / s z) =ᶠ[𝓝[≠] 0] g)
    (z t : ℂ) (hz : z ∉ L.lattice) : B z t = t - ζ z := by
  have he : (fun u => B u 0 + ζ u) =ᶠ[𝓝[≠] 0] (fun u => b u + g u) := by
    filter_upwards [eb,eg] with u hu hv
    rw [← hu,← hv]
    ring
  obtain ⟨F,d,p,h⟩ := vectorFill L _ _ (fun u hu => (hd u hu).add (hζ u hu)) per (hb.add hg) he
  have hn : -z ∉ L.lattice := by simpa using hz
  have e := (vectorPeriodic L F d p z).trans (vectorPeriodic L F d p (-z)).symm
  rw [h z hz,h (-z) hn,Pi.add_apply,Pi.add_apply,inv z hz,oddζ z hz] at e
  rw [vertical z hz t]
  linear_combination e / 2

#print axioms vectorNormalize
end Q484.HeightFull

