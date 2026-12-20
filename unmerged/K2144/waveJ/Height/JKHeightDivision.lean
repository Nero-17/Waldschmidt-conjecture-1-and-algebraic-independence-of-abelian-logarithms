import JHeightTorsion

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj

namespace Q484.AddChange

theorem quadraticHeight_division {G : Type*} [AddCommGroup G]
    {h : G → ℝ} (quad : ∀ (m : ℕ) z, h (m • z) = (m : ℝ)^2 * h z)
    {P Q T : G} {d m : ℕ} (hd : d ≠ 0) (hm : m ≠ 0) (ht : m • T = 0)
    (he : d • Q = P + T) : h Q = h P / (d : ℝ)^2 := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have eq : m • (d • Q) = m • P := by rw [he, smul_add, ht, add_zero]
  apply (eq_div_iff (pow_ne_zero 2 hd')).2
  rw [mul_comm, ← quad d Q]
  exact quadraticHeight_eq_of_common_multiple quad hm eq

/-- The chart and coordinates of Q are fixed before choosing any division
relation. The comparison constant is uniform in the torsion order. -/
theorem SilvermanGeometric.division_upper {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (src : SilvermanGeometric A) :
    ∃ (n : ℕ) (e : A.variety.left ⟶ space (Fin n) K),
      IsClosedImmersion e ∧ e ≫ projection (Fin n) K = A.variety.hom ∧
      ∃ (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C : ℝ),
        (∀ (m : ℕ) z, h (m • z) = (m : ℝ)^2 * h z) ∧
        ∀ Q : A.pointsOver (AlgebraicClosure K), ∃ (b : Fin n)
          (hz : Q.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)
          (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F)
          (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n → F),
          x b ≠ 0 ∧ (∀ i, σ (x i / x b) = pivotRatios e b Q hz i) ∧
          |Height.logHeight x / Module.finrank ℚ F - h Q| ≤ C ∧
          ∀ P T : A.pointsOver (AlgebraicClosure K), ∀ d m : ℕ,
            d ≠ 0 → m ≠ 0 → m • T = 0 → d • Q = P + T →
            Height.logHeight x / Module.finrank ℚ F ≤ h P / (d : ℝ)^2 + C := by
  obtain ⟨n,e,closed,proj,h,C,quad,comparison⟩ := src
  refine ⟨n,e,closed,proj,h,C,quad,?_⟩
  intro Q
  obtain ⟨b,hz,F,fieldF,nfF,algF,σ,x,hb,hx,bound⟩ := comparison Q
  refine ⟨b,hz,F,fieldF,nfF,algF,σ,x,hb,hx,bound,?_⟩
  intro P T d m hd hm ht he
  rw [← quadraticHeight_division quad hd hm ht he, add_comm (h Q)]
  exact sub_le_iff_le_add.mp (abs_le.mp bound).2

end Q484.AddChange
