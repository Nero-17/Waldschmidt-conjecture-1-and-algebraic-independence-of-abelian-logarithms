import Q484.HeightSilvermanGeometric

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj

namespace Q484.AddChange

theorem quadraticHeight_eq_of_common_multiple {G : Type*} [AddCommGroup G]
    {h : G → ℝ} (quad : ∀ (m : ℕ) z, h (m • z) = (m : ℝ)^2 * h z)
    {m : ℕ} (hm : m ≠ 0) {x y : G} (he : m • x = m • y) : h x = h y := by
  have hreal : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  apply mul_left_cancel₀ (pow_ne_zero 2 hreal)
  rw [← quad m x, ← quad m y, he]

/-- Use the same projective chart and the same field witness for every
torsion translate, with the height of the untranslated point. -/
theorem SilvermanGeometric.translation_bound {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (src : SilvermanGeometric A) :
    ∃ (n : ℕ) (e : A.variety.left ⟶ space (Fin n) K),
      IsClosedImmersion e ∧ e ≫ projection (Fin n) K = A.variety.hom ∧
      ∃ (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C : ℝ),
        (∀ (m : ℕ) z, h (m • z) = (m : ℝ)^2 * h z) ∧
        ∀ z : A.pointsOver (AlgebraicClosure K), ∃ (b : Fin n)
          (hz : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)
          (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F)
          (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n → F),
          x b ≠ 0 ∧ (∀ i, σ (x i / x b) = pivotRatios e b z hz i) ∧
          ∀ t : A.pointsOver (AlgebraicClosure K), ∀ m : ℕ, m ≠ 0 → m • t = 0 →
            |Height.logHeight x / Module.finrank ℚ F - h (z + t)| ≤ C := by
  obtain ⟨n,e,closed,proj,h,C,quad,comparison⟩ := src
  refine ⟨n,e,closed,proj,h,C,quad,?_⟩
  intro z
  obtain ⟨b,hz,F,fieldF,nfF,algF,σ,x,hb,hx,bound⟩ := comparison z
  refine ⟨b,hz,F,fieldF,nfF,algF,σ,x,hb,hx,?_⟩
  intro t m hm ht
  have he : m • (z + t) = m • z := by rw [smul_add, ht, add_zero]
  rw [quadraticHeight_eq_of_common_multiple quad hm he]
  exact bound

end Q484.AddChange
