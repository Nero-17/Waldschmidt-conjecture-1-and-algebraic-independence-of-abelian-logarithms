import Q484.AddChange.RowLocal
import Q484.AddChange.Weighted
import Q484.HeightFull.MarkedRatioPlace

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
theorem markedVectorLocal :
    ∃ (M : I → ℕ) (d C : I → ℝ), (∀ t, 0 < M t) ∧ (∀ t, 0 ≤ d t) ∧ (∀ t, 0 ≤ C t) ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] {J : I → Type}
      (a : Values (F := F) J) (Y : I → E.ambientPoints F) (n j : ℕ), 0 < n → j ≤ n →
      (∀ t, n • Y t = j • restrictPoints E.total (fieldPointArrow K F) (R t)) →
      ∀ (hy : ∀ t, (E.project _ (Y t)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i),
      (∀ t, a.B t = ambientEval V (Y t).toMul (hV (hy t)) b₀) →
      let x := fun t => pivotRatios e i (E.project _ (Y t)) (hy t)
      ∀ (l : FinitePlace F → ℝ) (u : InfinitePlace F → ℝ),
      (∀ (v : FinitePlace F) t, logSize (x t) v.1 ≤ l v) → (∀ (v : InfinitePlace F) t, logSize (x t) v.1 ≤ u v) →
      (∀ (v : FinitePlace F) t, v (a.B t) ≤ Real.exp
        (Real.log ((v (M t:F))⁻¹) + d t * (l v +
          (Real.log ((v (M t:F))⁻¹) + Real.log ((v (n:F))⁻¹))))) ∧
      (∀ (v : InfinitePlace F) t, ‖v.embedding (a.B t)‖ ≤ Real.exp (C t + d t * u v)) := by
  choose M d C hM hd hC h using fun t => rowLocal E e he i V hV (fun _ : Unit => b₀) (R t)
  refine ⟨M,d,C,hM,hd,hC,?_⟩
  intro F _ _ _ J a Y n j hn hj hY hy hb x l u hl hu
  have h₁ t := h t F (Y t) n j hn hj (hY t) (hy t) (hV (hy t))
  constructor
  · intro v t
    rw [hb t]
    exact ((h₁ t).1 v ()).trans (Real.exp_le_exp.mpr
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (hl v t) le_rfl) (hd t))))
  · intro v t
    rw [hb t]
    exact ((h₁ t).2 v ()).trans (Real.exp_le_exp.mpr
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hu v t) (hd t))))

#print axioms markedVectorLocal
end Q484.HeightFull
