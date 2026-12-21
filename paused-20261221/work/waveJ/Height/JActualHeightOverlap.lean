import JMHeightRing

namespace Q484.Height.SegreChart

theorem actualOverlapNormalize {R : Type*} [CommRing R]
    (a b t : R) (ht : a * b * t = 1) :
    a * (b * t) = 1 ∧ b * (a * t) = 1 ∧
      ∀ x y : R, (x * (b * t)) * (y * (a * t)) = x * y * t := by
  refine ⟨by rw [← mul_assoc, ht], by rw [← mul_assoc, mul_comm b a, ht], ?_⟩
  intro x y
  calc
    _ = x * y * t * (a * b * t) := by ring
    _ = x * y * t := by rw [ht, mul_one]

theorem actualOverlapSegre {I J : Type} (K : Type) [Field K]
    (a : I) (b : J) [DecidableEq I] [DecidableEq J]
    {R : Type*} [CommRing R]
    (φ : MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K →+* R)
    (c : I) (d : J) (t : R)
    (ht : φ (chartMap K a b (chartCoord K a b c d)) * t = 1) (i : I) (j : J) :
    (φ (chartMap K a b (chartCoord K a b i b)) *
      (φ (chartMap K a b (chartCoord K a b a d)) * t)) *
    (φ (chartMap K a b (chartCoord K a b a j)) *
      (φ (chartMap K a b (chartCoord K a b c b)) * t)) =
      φ (chartMap K a b (chartCoord K a b i j)) * t := by
  have split (u : I) (v : J) :
      φ (chartMap K a b (chartCoord K a b u v)) =
      φ (chartMap K a b (chartCoord K a b u b)) *
        φ (chartMap K a b (chartCoord K a b a v)) := by
    by_cases hu : u = a <;> by_cases hv : v = b <;>
      simp [chartMap_coord, hu, hv, map_mul]
  rw [split c d] at ht
  rw [split i j]
  exact (actualOverlapNormalize _ _ t ht).2.2 _ _

end Q484.Height.SegreChart
