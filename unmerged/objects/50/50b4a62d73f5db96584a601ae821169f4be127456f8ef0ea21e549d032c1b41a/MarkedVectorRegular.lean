import Q484.HeightFull.MarkedVectorBounds
import Q484.HeightFull.VectorUniform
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
theorem markedVectorRegular (A₀ : Fin 5 → K) {D : ℝ} (hD : 0 ≤ D) :
    ∃ (M : I → ℕ) (d C : I → ℝ) (B H : ℝ),
      (∀ t, 0 < M t) ∧ (∀ t, 0 ≤ d t) ∧ (∀ t, 0 ≤ C t) ∧ 0 ≤ B ∧ 0 ≤ H ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
    ∃ (f : FinitePlace F → ℝ) (g : InfinitePlace F → ℝ),
      (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ g v) ∧ (∀ s, coefficientCost s f g ≤ B) ∧
    let cf := fun t (v : FinitePlace F) => Real.log ((v (M t:F))⁻¹) +
      d t * (2*f v + Real.log ((v (M t:F))⁻¹))
    let cg := fun t (v : InfinitePlace F) => C t + d t * (2*g v + 4)
    (∀ t s, coefficientCost s (cf t) (cg t) ≤ H) ∧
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
      (∀ (v : FinitePlace F) t, v (a.B t) ≤
        Real.exp (cf t v + d t * (3*l v + Real.log ((v (n:F))⁻¹)))) ∧
      (∀ (v : InfinitePlace F) t, ‖v.embedding (a.B t)‖ ≤ Real.exp (cg t v + d t * (3*u v))) ∧
      ((∀ s, coefficientCost s l u ≤ D) →
        jointEnvelope (fun z => ∃ t, a.B t = z) (Fintype.card I * (H * (1 + Real.log n)))) := by
  obtain ⟨M,d,C,B,hM,hd,hC,hB,loc⟩ := markedVectorBounds E e he i V hV b₀ R A₀
  obtain ⟨H,hH,h⟩ := vectorUniform M d C hM hd hC hB hD
  refine ⟨M,d,C,B,H,hM,hd,hC,hB,hH,?_⟩
  intro F _ _ _
  obtain ⟨f,g,hf,hg,hfg,hrow⟩ := loc F
  refine ⟨f,g,hf,hg,hfg,?_⟩
  intro cf cg
  constructor
  · intro t s
    have hzero : ∀ r, coefficientCost (K := F) r (fun _ => 0) (fun _ => 0) ≤ D := by
      intro r
      simpa [coefficientCost] using hD
    have hsum := (weighted s (fun v => 3*0 + 2*f v) (fun v => 3*0 + 2*g v + 4)
      (M t) 1 (hM t) one_pos (d t) (C t) (hd t)).trans
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (add_le_add (vectorPivotBudget _ _ f g hzero hfg s) le_rfl) (hd t))).trans (h 1 one_pos t).1)
    simpa [cf,cg] using hsum
  intro J a Y n j hn hj hY hy hb x c X Z eqn hx l u hl hu hlx hux
  obtain ⟨hfin,hinf,hcost⟩ := hrow a Y n j hn hj hY hy hb X Z eqn hx l u hl hu hlx hux
  refine ⟨?_,?_,fun hc => hcost hc (fun t => (h n hn t).1)⟩
  · intro v t
    refine (hfin v t).trans (Real.exp_le_exp.mpr (le_of_eq ?_))
    dsimp [cf]
    ring
  · intro v t
    refine (hinf v t).trans (Real.exp_le_exp.mpr (le_of_eq ?_))
    dsimp [cg]
    ring

#print axioms markedVectorRegular
end Q484.HeightFull
