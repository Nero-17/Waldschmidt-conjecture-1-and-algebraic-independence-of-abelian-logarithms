import Q484.HeightSilvermanGeometric

namespace Q484.JointCrystal
open Q484.Geometry Q484.AddChange Q484.Projection.ProjectiveChart
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

/-- A single chart system and error constant work for every choice of
division point, including the lifts selected by analytic descent. -/
theorem cm_selected_division_height {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (src : SilvermanGeometric A)
    {E : Type} [AddCommGroup E]
    (b : A.pointsOver (AlgebraicClosure K) ≃+ E) :
    ∃ (n : ℕ) (e : A.variety.left ⟶ space (Fin n) K),
      IsClosedImmersion e ∧ e ≫ projection (Fin n) K = A.variety.hom ∧
      ∃ (h : E → ℝ) (C : ℝ), ∀ (m : ℕ), 0 < m → ∀ P Q : E, m • Q = P →
        h Q = h P / (m : ℝ)^2 ∧
        ∃ (i : Fin n)
          (hz : (b.symm Q).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K i)
          (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F)
          (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n → F),
          x i ≠ 0 ∧ (∀ j, σ (x j / x i) = pivotRatios e i (b.symm Q) hz j) ∧
          |Height.logHeight x / Module.finrank ℚ F - h P / (m : ℝ)^2| ≤ C := by
  obtain ⟨n,e,closed,proj,h,C,quad,compare⟩ := src
  refine ⟨n,e,closed,proj,fun z => h (b.symm z),C,?_⟩
  intro m hm P Q hQ
  have scale : h (b.symm Q) = h (b.symm P) / (m : ℝ)^2 := by
    apply (eq_div_iff (by positivity : (m : ℝ)^2 ≠ 0)).2
    rw [← hQ, map_nsmul, quad, mul_comm]
  refine ⟨scale, ?_⟩
  obtain ⟨i,hz,F,f,nf,a,σ,x,hi,hx,bound⟩ := compare (b.symm Q)
  refine ⟨i,hz,F,f,nf,a,σ,x,hi,hx,?_⟩
  rw [scale] at bound
  exact bound

end Q484.JointCrystal
