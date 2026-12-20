import Q484.HeightFull.MarkedVectorLocal
import Q484.HeightFull.MarkedVectorRows
import Q484.HeightFull.VectorPivot
import Q484.HeightFull.VectorBudget
import Q484.HeightFull.VectorCoefficients
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {K I : Type} [Field K] [NumberField K] [Fintype I] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (i : Fin 3) (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) ≤ V)
    (b₀ : Γ(E.total.left,V)) (R : I → E.points)


include he hV in
theorem markedVectorBounds (A₀ : Fin 5 → K) :
    ∃ (M : I → ℕ) (d C : I → ℝ) (B : ℝ),
      (∀ t, 0 < M t) ∧ (∀ t, 0 ≤ d t) ∧ (∀ t, 0 ≤ C t) ∧ 0 ≤ B ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
    ∃ (f : FinitePlace F → ℝ) (g : InfinitePlace F → ℝ),
      (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ g v) ∧ (∀ s, coefficientCost s f g ≤ B) ∧
    ∀ {J : I → Type}
      (a : Values (F := F) J) (Y : I → E.ambientPoints F) (n j : ℕ), 0 < n → j ≤ n →
      (∀ t, n • Y t = j • restrictPoints E.total (fieldPointArrow K F) (R t)) →
      ∀ (hy : ∀ t, (E.project _ (Y t)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i),
      (∀ t, a.B t = ambientEval V (Y t).toMul (hV (hy t)) b₀) →
      let x := fun t => pivotRatios e i (E.project _ (Y t)) (hy t)
      let c := fun i => algebraMap K F (A₀ i)
      ∀ (X Z : I → F),
      (∀ t, Z t^2 + c 0*X t*Z t + c 2*Z t = X t^3 + c 1*X t^2 + c 3*X t + c 4) →
      (∀ t h, x t h = X t ∨ x t h = Z t ∨ x t h = 1) →
      ∀ (l : FinitePlace F → ℝ) (u : InfinitePlace F → ℝ),
      (∀ v, 0 ≤ l v) → (∀ v, 0 ≤ u v) →
      (∀ (v : FinitePlace F) t, v (X t) ≤ Real.exp (l v)) →
      (∀ (v : InfinitePlace F) t, v (X t) ≤ Real.exp (u v)) →
      (∀ (v : FinitePlace F) t, v (a.B t) ≤ Real.exp
        (Real.log ((v (M t:F))⁻¹) + d t * (3*l v + 2*f v +
          (Real.log ((v (M t:F))⁻¹) + Real.log ((v (n:F))⁻¹))))) ∧
      (∀ (v : InfinitePlace F) t, ‖v.embedding (a.B t)‖ ≤
        Real.exp (C t + d t * (3*u v + 2*g v + 4))) ∧
      ∀ {D H : ℝ}, (∀ s, coefficientCost s l u ≤ D) →
        (∀ t, Real.log (M t) + C t + d t * (3*D + 2*B + 4 +
          (Real.log (M t) + Real.log n)) ≤ H) →
        jointEnvelope (fun z => ∃ t, a.B t = z) (Fintype.card I * H) := by
  obtain ⟨M,d,C,hM,hd,hC,loc⟩ := markedVectorLocal E e he i V hV b₀ R
  obtain ⟨B,hB,hcf⟩ := Q484.Height.vectorCoefficients A₀
  refine ⟨M,d,C,B,hM,hd,hC,hB,?_⟩
  intro F _ _ _
  obtain ⟨f,g,hf,hg,hfg,hf',hg'⟩ := hcf F
  refine ⟨f,g,hf,hg,hfg,?_⟩
  intro J a Y n j hn hj hY hy hb x c X Z eqn hx l u hl hu hlx hux
  have bounds := loc F a Y n j hn hj hY hy hb (fun v => 3*l v + 2*f v)
    (fun v => 3*u v + 2*g v + 4)
    (fun v t => Q484.Height.vectorPivotLogFinite v (eqn t) (hf v) (hl v)
      (hf' v 0) (hf' v 1) (hf' v 2) (hf' v 3) (hf' v 4) (hlx v t) (x t) (hx t))
    (fun v t => Q484.Height.vectorPivotLog v.1 (eqn t) (hg v) (hu v)
      (hg' v 0) (hg' v 1) (hg' v 2) (hg' v 3) (hg' v 4) (hux v t) (x t) (hx t))
  refine ⟨bounds.1,bounds.2,?_⟩
  intro D H hD hH
  exact markedVectorRows a n hn M d C hM hd hC (fun v => 3*l v + 2*f v) (fun v => 3*u v + 2*g v + 4)
    (fun v => by have := hl v; have := hf v; positivity)
    (fun v => by have := hu v; have := hg v; positivity)
    bounds (vectorPivotBudget l u f g hD hfg) hH

#print axioms markedVectorBounds
end Q484.HeightFull
