import JCMFiber
import JCMHeight

namespace Q484.JointCrystal
open Q484.Geometry Q484.AddChange Q484.Projection.ProjectiveChart
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

theorem cm_unique_local_lift_height {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (src : SilvermanGeometric A)
    {E : Type} [AddCommGroup E]
    (b : A.pointsOver (AlgebraicClosure K) ≃+ E)
    {L T : Type*} [AddCommGroup L] [Finite T]
    (j : E →+ L) (inj : Function.Injective j) :
    ∃ (n : ℕ) (e : A.variety.left ⟶ space (Fin n) K),
      IsClosedImmersion e ∧ e ≫ projection (Fin n) K = A.variety.hom ∧
      ∃ (h : E → ℝ) (C : ℝ), ∀ (m : ℕ), 0 < m →
        ({x : E // m • x = 0} ≃ T) → ({y : L // m • y = 0} ≃ T) →
        Function.Surjective (fun x : E => m • x) →
        ∀ (P : E) (y : L), m • y = j P →
        ∃! Q : E, (m • Q = P ∧ j Q = y) ∧
          h Q = h P / (m : ℝ)^2 ∧
          ∃ (i : Fin n)
            (hz : (b.symm Q).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K i)
            (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F)
            (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n → F),
            x i ≠ 0 ∧ (∀ k, σ (x k / x i) = pivotRatios e i (b.symm Q) hz k) ∧
            |Height.logHeight x / Module.finrank ℚ F - h P / (m : ℝ)^2| ≤ C := by
  obtain ⟨n,e,closed,proj,h,C,he⟩ := cm_selected_division_height src b
  refine ⟨n,e,closed,proj,h,C,?_⟩
  intro m hm left right div P y hy
  obtain ⟨Q,hQ,unique⟩ := cm_fiber_of_equal_labels j inj m left right div P y hy
  exact ⟨Q, ⟨hQ, he m hm P Q hQ.1⟩, fun z hz => unique z hz.1⟩

end Q484.JointCrystal
