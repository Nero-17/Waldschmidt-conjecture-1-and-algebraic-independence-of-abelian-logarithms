import Q484.AddSection.Standard
import Q484.AddChange.Pivot

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddSection
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {K I : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)

include he hs in
theorem vectorChordRegular (a : Fin 3 → I) :
    ∃ P : Fin E.degree → MvPolynomial (Fin 3 × I) K,
      ∀ (L : Type) [Field L] [Algebra K L] (y : Fin 3 → A.pointsOver L)
        (hy : ∀ r, (y r).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K (a r)),
      y 0 + y 1 = y 2 →
      let b := fun r => sectionValueAt E e s (a r) (y r) (hy r)
      b 0 + b 1 - b 2 = E.ambientKernel L (fun i =>
        MvPolynomial.aeval (fun j : Fin 3 × I =>
          pivotRatios e (a j.1) (y j.1) (hy j.1) j.2) (P i)) := by
  obtain ⟨P,hP⟩ := standardPolynomials E e he s hs a
  refine ⟨P,?_⟩
  intro L _ _ y hy hadd b
  have proj (r : Fin 3) : E.project _ (b r) = y r :=
    sectionValueAt_project E e s hs (a r) (y r) (hy r)
  have h := hP L y hy hadd (b 0) (b 1) (proj 0) (proj 1)
  unfold b at h
  rw [vectorAt_self, vectorAt_self, zero_add, zero_add] at h
  exact (vectorAt_spec E (b 0 + b 1) (b 2) (by rw [map_add,proj,proj,proj,hadd])).symm.trans
    (congrArg (E.ambientKernel L) h)

theorem vectorChordAnalytic [Algebra K ℂ] {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (P : MvPolynomial (Fin 3 × I) K) (g : D → Fin 3 × I → ℂ)
    (z : D) (ha : ∀ j, AnalyticAt ℂ (fun w => g w j) z) :
    AnalyticAt ℂ (fun w => MvPolynomial.aeval (g w) P) z := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C]; exact analyticAt_const
  | add a b ia ib => simp only [map_add]; exact ia.add ib
  | mul_X a j ia => simp only [map_mul, MvPolynomial.aeval_X]; exact ia.mul (ha j)

#print axioms vectorChordRegular
#print axioms vectorChordAnalytic
end Q484.HeightFull
