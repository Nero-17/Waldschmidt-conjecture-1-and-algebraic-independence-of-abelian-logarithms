import JMapSevenN6BKWeakInverse
import JMapSevenN6AdjointFormGraph
import JMapSevenN6ClosedTestProjection

namespace Q484.Projection
open Q484.PackSeven
open scoped InnerProductSpace

/-- Solve the closed relation on closed data using the energy inequality
only on its restricted adjoint. The norm identity also proves uniqueness
of the minimizing solution. -/
theorem n6ClosedGraphSolution {U H : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : Submodule ℝ (WithLp 2 (U × H))) (hS : IsClosed (S : Set (WithLp 2 (U × H))))
    (K : Submodule ℝ H) (hK : IsClosed (K : Set H))
    (rangeK : ∀ p : WithLp 2 (U × H), p ∈ S → p.snd ∈ K)
    (c : ℝ) (M : ℕ) (hc : 0 < c) (hM : 0 < M)
    (energy : ∀ y ∈ K, ∀ z : U, (∀ p ∈ S, ⟪y, p.snd⟫_ℝ = ⟪z, p.fst⟫_ℝ) →
      c * (M : ℝ) * ‖y‖ ^ 2 ≤ ‖z‖ ^ 2) :
    ∃ T : H →L[ℝ] U, T 0 = 0 ∧
      (∀ f : H, Real.sqrt (c * (M : ℝ)) * ‖T f‖ ≤ ‖f‖) ∧
      ∀ f ∈ K, WithLp.toLp 2 (T f,f) ∈ S ∧
        (∀ v : U, WithLp.toLp 2 (v,(0 : H)) ∈ S → ⟪T f,v⟫_ℝ = 0) ∧
        ∀ u : U, WithLp.toLp 2 (u,f) ∈ S →
          ‖T f‖ ≤ ‖u‖ ∧ ‖u‖ ^ 2 = ‖T f‖ ^ 2 + ‖u - T f‖ ^ 2 ∧
          (‖u‖ = ‖T f‖ ↔ u = T f) := by
  obtain ⟨_,complete,j,D,_,graph,relation⟩ := n6AdjointFormGraph S K hK
  letI : CompleteSpace ↥(n6AdjointRelation S K) := complete
  have adj (w : n6AdjointRelation S K) :
      j w ∈ K ∧ ∀ p ∈ S, ⟪j w,p.snd⟫_ℝ = ⟪D w,p.fst⟫_ℝ :=
    (relation (j w) (D w)).mp ⟨w,rfl,rfl⟩
  obtain ⟨R,weak⟩ := n6BKWeakInverse j D c M hc hM graph
    (fun w => energy (j w) (adj w).1 (D w) (adj w).2)
  let T := D.comp R
  refine ⟨T,map_zero T,fun f => (weak f).2.2,?_⟩
  intro f hf
  have sol : WithLp.toLp 2 (T f,f) ∈ S := by
    apply n6ClosedTestProjection S hS K hK rangeK (T f) f hf
    intro y hy z h
    obtain ⟨w,hj,hD⟩ := (relation y z).mpr ⟨hy,h⟩
    rw [← hj,← hD]
    exact (weak f).1 w
  have value (u : U) (g : H) (h : WithLp.toLp 2 (u,g) ∈ S) :
      ⟪T f,u⟫_ℝ = ⟪j (R f),g⟫_ℝ :=
    ((adj (R f)).2 _ h).symm
  refine ⟨sol,fun v hv => (value v 0 hv).trans (inner_zero_right _),?_⟩
  intro u hu
  have perp : ⟪T f,u - T f⟫_ℝ = 0 := by
    rw [inner_sub_right,value u f hu,value (T f) f sol,sub_self]
  have normId := norm_add_sq_real (T f) (u - T f)
  rw [show T f + (u - T f) = u by abel,perp,mul_zero,add_zero] at normId
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq normId.symm),normId,?_⟩
  constructor
  · intro eq
    have hz : ‖u - T f‖ ^ 2 = 0 := by rw [eq] at normId; linarith only [normId]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
  · intro eq
    rw [eq]

#print axioms n6ClosedGraphSolution
end Q484.Projection
