import JTGeoCoset

open NumberField
open scoped Classical
namespace Q484.Refs25
variable {K : Type} [Field K] [NumberField K]
    (s : Finset (FinitePlace K)) (r : FinitePlace K → ℝ)
    (hr : ∀ v ∈ s, 0 ≤ r v)

theorem JZCGeo_coset_difference
    (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    (hI : ∀ z : K, z ∈ I ↔ z ∈ JSGeoBallLattice s r hr)
    (ξ x y : K) (hx : x - ξ ∈ I) (hy : y - ξ ∈ I) :
    x - y ∈ JSGeoBallLattice s r hr := by
  have hd := (JSGeoBallLattice s r hr).sub_mem ((hI _).mp hx) ((hI _).mp hy)
  rw [sub_sub_sub_cancel_right] at hd
  exact hd

theorem JZCGeo_sample_congruence
    (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    (hI : ∀ z : K, z ∈ I ↔ z ∈ JSGeoBallLattice s r hr)
    (c : FinitePlace K → K) (ξ x : K)
    (hξ : ξ ∈ JTGeoBalls s c r) :
    x ∈ JTGeoBalls s c r ↔ x - ξ ∈ I :=
  (JTGeoBalls_mem s c r hr ξ hξ x).trans (hI _).symm

-- Case (2): the prescribed residue is ξ * c at v and zero elsewhere.
theorem JZCGeo_sample_change
    (v : FinitePlace K) (ξ c x y : K)
    (hx : x ∈ JTGeoBalls s (fun w => if w = v then ξ * c else 0) r)
    (hy : y ∈ JTGeoBalls s (fun w => if w = v then ξ * c else 0) r) :
    x - y ∈ JSGeoBallLattice s r hr :=
  (JTGeoBalls_mem s _ r hr y hy x).mp hx

end Q484.Refs25
