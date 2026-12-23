import JMapBridgeN6CoreGraphClosure
import JMapBridgeN6CoreGeometricOperator

namespace Q484.PackSeven
open Q484.Projection
set_option maxHeartbeats 2000000

variable {I E Hc Uc : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Hc] [InnerProductSpace ℝ Hc]
    [NormedAddCommGroup Uc] [InnerProductSpace ℝ Uc]
    (D : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] Hc)
    (ιU : E →ₗᵢ[ℝ] Uc)
    (P : Uc →L[ℝ] Uc) (L : Submodule ℝ Uc) (C : ℝ)

theorem n6KernelProjectionRange
    (gap : ∀ u : E, ‖ιU u - P (ιU u)‖ ≤ C * ‖n6CoreForm ιH (fun i => D i u)‖)
    (closed : IsClosed (L : Set Uc)) (proj : ∀ u : E, P (ιU u) ∈ L) :
    ∀ s : Uc, WithLp.toLp 2 (s,(0 : Hc)) ∈ n6GraphS D ιH ιU →
      s ∈ L ∧ P s = s := by
  let R := (LinearMap.range (n6GraphPairMap D ιH ιU) : Set (WithLp 2 (Uc × Hc)))
  have bound : R ⊆ {p | ‖p.fst - P p.fst‖ ≤ C * ‖p.snd‖} := by
    rintro _ ⟨u,rfl⟩
    exact gap u
  have image : R ⊆ (fun p : WithLp 2 (Uc × Hc) => P p.fst) ⁻¹' (L : Set Uc) := by
    rintro _ ⟨u,rfl⟩
    exact proj u
  have hc : IsClosed {p : WithLp 2 (Uc × Hc) | ‖p.fst - P p.fst‖ ≤ C * ‖p.snd‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  intro s hs
  have hm : WithLp.toLp 2 (s,(0 : Hc)) ∈ closure R := hs
  have h : ‖s - P s‖ ≤ C * ‖(0 : Hc)‖ := closure_minimal bound hc hm
  have hL : P s ∈ L := closure_minimal image (closed.preimage (by fun_prop)) hm
  rw [norm_zero, mul_zero] at h
  have eq : s = P s := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  exact ⟨by rw [eq]; exact hL, eq.symm⟩

/- N6Kodaira, closed graph step before the local mean estimate. Supply this
   result as algebraize to n6CoreGeometricOperator with the same D, ιH, ιU,
   Rep and value. Replace P, C and gap by the geometric projection and its
   spectral estimate on the smooth core. Identify L with the closed space
   of algebraic sections and discharge closed, proj and represent there.
   Recheck the operator call after these substitutions. -/
theorem n6KernelProjectionAlgebraize {X Sec : Type*}
    (gap : ∀ u : E, ‖ιU u - P (ιU u)‖ ≤ C * ‖n6CoreForm ιH (fun i => D i u)‖)
    (closed : IsClosed (L : Set Uc)) (proj : ∀ u : E, P (ιU u) ∈ L)
    (Rep : Uc → (X → ℂ) → Prop) (value : Sec → X → ℂ)
    (represent : ∀ s ∈ L, ∃ sec : Sec, Rep s (value sec)) :
    ∀ s : Uc, WithLp.toLp 2 (s,(0 : Hc)) ∈ n6GraphS D ιH ιU →
      ∃ sec : Sec, Rep s (value sec) := by
  intro s hs
  exact represent s (n6KernelProjectionRange D ιH ιU P L C gap closed proj s hs).1

#print axioms n6KernelProjectionAlgebraize
end Q484.PackSeven
