import JUGeoCoset

open NumberField
namespace Q484.Refs25
variable {K : Type} [Field K] [NumberField K]

theorem JUGeo_integral_mul_le (a : 𝓞 K) (x : K) (v : FinitePlace K) :
    v ((a : K) * x) ≤ v x := by
  have ha : v (a : K) ≤ 1 := by
    have hint : IsIntegral ℤ (a : K) := a.property
    first
    | exact v.apply_le_one_of_isIntegral hint
    | exact v.apply_le_one a
    | exact v.apply_le_one_of_isInteger a
    | exact v.apply_le_one_of_isIntegral (a : K) hint
    | exact v.apply_le_one_of_isInteger (a : K) ⟨a, rfl⟩
    | exact v.apply_le_one_of_mem_ringOfIntegers a
  rw [← FinitePlace.norm_embedding_eq v] at ha ⊢
  rw [map_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ha

theorem JUGeo_lattice_smul (s : Finset (FinitePlace K)) (r : FinitePlace K → ℝ)
    (hr : ∀ v ∈ s, 0 ≤ r v) (a : 𝓞 K) {x : K}
    (hx : x ∈ JSGeoBallLattice s r hr) :
    a • x ∈ JSGeoBallLattice s r hr := by
  rw [Algebra.smul_def]
  change (a : K) * x ∈ JSGeoBallLattice s r hr
  exact ⟨fun v hv => (JUGeo_integral_mul_le a x v).trans (hx.1 v hv),
    fun v hv => (JUGeo_integral_mul_le a x v).trans (hx.2 v hv)⟩

def JUGeoBallModule (s : Finset (FinitePlace K)) (r : FinitePlace K → ℝ)
    (hr : ∀ v ∈ s, 0 ≤ r v) : Submodule (𝓞 K) K where
  carrier := JSGeoBallLattice s r hr
  zero_mem' := (JSGeoBallLattice s r hr).zero_mem
  add_mem' := fun hx hy => (JSGeoBallLattice s r hr).add_mem hx hy
  smul_mem' := fun a _ hx => JUGeo_lattice_smul s r hr a hx

theorem JUGeo_lattice_linear_combination
    (s : Finset (FinitePlace K)) (r : FinitePlace K → ℝ)
    (hr : ∀ v ∈ s, 0 ≤ r v) (a b : 𝓞 K) {x y : K}
    (hx : x ∈ JSGeoBallLattice s r hr) (hy : y ∈ JSGeoBallLattice s r hr) :
    a • x + b • y ∈ JSGeoBallLattice s r hr :=
  (JSGeoBallLattice s r hr).add_mem
    (JUGeo_lattice_smul s r hr a hx) (JUGeo_lattice_smul s r hr b hy)

end Q484.Refs25
