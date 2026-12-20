import Q484.Height.Lattice
import Q484.HeightFull.RankRegulatorStatement

namespace Q484.Height
open scoped TensorProduct

theorem regulator_polar_gram_image {p : ℕ} [Fact p.Prime]
    {I J G L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup G] [Field L] [Algebra ℚ_[p] L]
    (P : I → G) (h : G → ℚ_[p])
    (B : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] G))
    (hb : ∀ x y, B ((1 : ℚ_[p]) ⊗ₜ[ℤ] x) ((1 : ℚ_[p]) ⊗ₜ[ℤ] y) = heightPolar h x y)
    (C : LinearMap.BilinForm L (I → L))
    (hc : ∀ i j, C (Pi.single i 1) (Pi.single j 1) =
      algebraMap ℚ_[p] L (heightPolar h (P i) (P j)))
    (x : J → I → ℚ_[p]) :
    let v := fun j => ∑ i, x j i • ((1 : ℚ_[p]) ⊗ₜ[ℤ] P i)
    let w := fun j i => algebraMap ℚ_[p] L (x j i)
    let M := Matrix.of fun j k => B (v j) (v k)
    let N := Matrix.of fun j k => C (w j) (w k)
    N = M.map (algebraMap ℚ_[p] L) ∧
      ∃ (q : ℚ) (u : ℤ_[p]ˣ), M.det = ((u : ℤ_[p]) : ℚ_[p]) * q ∧
        N.det = algebraMap ℚ_[p] L (((u : ℤ_[p]) : ℚ_[p]) * q) := by
  intro v w M N
  have hw (j : J) : w j = ∑ i, w j i • (Pi.single i 1 : I → L) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have he : N = M.map (algebraMap ℚ_[p] L) := by
    ext j k
    change C (w j) (w k) = algebraMap ℚ_[p] L (B (v j) (v k))
    rw [hw j, hw k]
    simp only [v, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hc, hb, map_mul, w]
  obtain ⟨q,u,hu⟩ := padic_unit_class_rational M.det
  refine ⟨he,q,u,hu,?_⟩
  rw [he, ← hu]
  exact ((algebraMap ℚ_[p] L).map_det M).symm

#print axioms regulator_polar_gram_image
end Q484.Height
