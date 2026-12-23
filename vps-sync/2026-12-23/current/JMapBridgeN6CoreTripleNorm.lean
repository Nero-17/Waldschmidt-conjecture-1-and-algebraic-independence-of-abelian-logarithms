import JMapSevenN6BKCommutator
import JMapSevenN6BKCoreLimit

namespace Q484.Projection
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
variable {I E H U W : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (D A : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H)
    (ιU : E →ₗᵢ[ℝ] U)
    (ιW : PiLp 2 (fun _ : I × I => E) →ₗᵢ[ℝ] W)

def n6CoreForm (y : I → E) : H := ιH (WithLp.toLp 2 y)

def n6CoreAdj (y : I → E) : U := ιU (∑ i, A i (y i))

def n6CoreAlt (y : I → E) : W :=
  ιW ((Real.sqrt 2)⁻¹ • (WithLp.toLp 2 (fun ij : I × I =>
    D ij.1 (y ij.2) - D ij.2 (y ij.1)) : PiLp 2 (fun _ : I × I => E)))

theorem n6CoreTripleNorm (y : I → E) :
    ‖n6CoreForm ιH y‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 ∧
    ‖n6CoreAdj A ιU y‖ ^ 2 = ‖∑ i, A i (y i)‖ ^ 2 ∧
    ‖n6CoreAlt D ιW y‖ ^ 2 =
      (1 / 2 : ℝ) * (∑ i, ∑ j, ‖D i (y j) - D j (y i)‖ ^ 2) := by
  refine ⟨?_,?_,?_⟩
  · unfold n6CoreForm
    rw [ιH.norm_map, PiLp.norm_sq_eq_of_L2]
    all_goals rfl
  · unfold n6CoreAdj
    rw [ιU.norm_map]
  · unfold n6CoreAlt
    rw [ιW.norm_map,norm_smul,mul_pow,Real.norm_of_nonneg (by positivity :
      0 ≤ (Real.sqrt 2)⁻¹),inv_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,one_div]
    all_goals rfl

/-- N6Kodaira calls this after constructing the geometric isometries and
the closed graph S with range in K. The adjoint and curvature identities
must come from the geometric core. The joint density parameter must be
discharged for this same triple. Regularity of the resulting T f is still
needed before applying the local point estimate in N6Mean. -/
theorem n6CoreTripleSolution [CompleteSpace H] [CompleteSpace U] [CompleteSpace W]
    (S : Submodule ℝ (WithLp 2 (U × H))) (hS : IsClosed (S : Set (WithLp 2 (U × H))))
    (K : Submodule ℝ H) (hK : IsClosed (K : Set H))
    (rangeK : ∀ p : WithLp 2 (U × H), p ∈ S → p.snd ∈ K)
    (c : ℝ) (M : ℕ) (hc : 0 < c) (hM : 0 < M)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (curvature : ∀ y : I → E, c * (M : ℝ) * (∑ i, ‖y i‖ ^ 2) ≤
      ∑ i, ∑ j, ⟪D j (A i (y i)) - A i (D j (y i)), y j⟫_ℝ)
    (dense : ∀ y ∈ K, ∀ z : U, (∀ p ∈ S, ⟪y,p.snd⟫_ℝ = ⟪z,p.fst⟫_ℝ) →
      (y,z,(0 : W)) ∈ closure (Set.range fun v : I → E =>
        (n6CoreForm ιH v,n6CoreAdj A ιU v,n6CoreAlt D ιW v))) :
    (∀ v : I → E, c * (M : ℝ) * ‖n6CoreForm ιH v‖ ^ 2 ≤
      ‖n6CoreAdj A ιU v‖ ^ 2 + ‖n6CoreAlt D ιW v‖ ^ 2) ∧
    (∀ y ∈ K, ∀ z : U, (∀ p ∈ S, ⟪y,p.snd⟫_ℝ = ⟪z,p.fst⟫_ℝ) →
      c * (M : ℝ) * ‖y‖ ^ 2 ≤ ‖z‖ ^ 2) ∧
    ∃ T : H →L[ℝ] U, T 0 = 0 ∧
      (∀ f : H, Real.sqrt (c * (M : ℝ)) * ‖T f‖ ≤ ‖f‖) ∧
      ∀ f ∈ K, WithLp.toLp 2 (T f,f) ∈ S ∧
        (∀ v : U, WithLp.toLp 2 (v,(0 : H)) ∈ S → ⟪T f,v⟫_ℝ = 0) ∧
        ∀ u : U, WithLp.toLp 2 (u,f) ∈ S →
          ‖T f‖ ≤ ‖u‖ ∧ ‖u‖ ^ 2 = ‖T f‖ ^ 2 + ‖u - T f‖ ^ 2 ∧
          (‖u‖ = ‖T f‖ ↔ u = T f) := by
  have bk (v : I → E) : c * (M : ℝ) * ‖n6CoreForm ιH v‖ ^ 2 ≤
      ‖n6CoreAdj A ιU v‖ ^ 2 + ‖n6CoreAlt D ιW v‖ ^ 2 := by
    obtain ⟨h₁,h₂,h₃⟩ := n6CoreTripleNorm D A ιH ιU ιW v
    rw [h₁,h₂,h₃]
    exact n6BKCommutator_lower D A adj v c M (curvature v)
  exact ⟨bk,n6BKCoreLimit S hS K hK rangeK c M hc hM
    (n6CoreForm ιH) (n6CoreAdj A ιU) (n6CoreAlt D ιW) bk dense⟩

#print axioms n6CoreTripleNorm
#print axioms n6CoreTripleSolution
end
end Q484.Projection
