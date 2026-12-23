import JMapBridgeN6LaplacianPairing
import JMapBridgeN6ResolventDenseCriterion
import JMapBridgeN6ResolventWeakLimit
import JMapBridgeN6WeakKernelLimit

namespace Q484.PackSeven
open Q484.Projection
open scoped InnerProductSpace

/- N6Kodaira, TeX 854. Use this as the weak test lift in
   n6WeakHarmonicSection for the Laplacian of the same core. Substitute
   the geometric D, A, ιH, ιU, adj and denseU. Discharge shifted by
   regularity of the shifted equation and first by identification of
   first-order weak closed sections. Recheck the section call after
   supplying those two independent geometric inputs. -/
theorem n6ResolventHarmonicLift {I E H U : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (D A : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H) (ιU : E →ₗᵢ[ℝ] U)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (denseU : DenseRange ιU)
    (shifted : ∀ x : U, (∀ v : E, ⟪x, ιU v + ιU (∑ i, A i (D i v))⟫_ℝ = 0) →
      ∃ u : E, ∀ v : E, ⟪x, ιU v⟫_ℝ = ⟪ιU u, ιU v⟫_ℝ)
    (first : ∀ x : U, (∀ i v, ⟪x, ιU (A i v)⟫_ℝ = 0) →
      ∃ u : E, ∀ v : E, ⟪x, ιU v⟫_ℝ = ⟪ιU u, ιU v⟫_ℝ) :
    ∀ x : U, (∀ v : E, ⟪x, ιU (∑ i, A i (D i v))⟫_ℝ = 0) →
      ∃ u : E, ∀ v : E, ⟪x, ιU v⟫_ℝ = ⟪ιU u, ιU v⟫_ℝ := by
  obtain ⟨d,L,hd,hL,pair,_⟩ := n6LaplacianPairing D A ιH ιU adj
  have pos (u : E) : 0 ≤ ⟪ιU u, L u⟫_ℝ := by
    rw [← pair u u, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have dense : DenseRange (fun v => ιU v + L v) := by
    apply n6ResolventDenseCriterion ιU denseU L pos
    intro x hx
    apply shifted x
    intro v
    rw [← hL v]
    exact hx v
  intro x hx
  have orth (v : E) : ⟪x, L v⟫_ℝ = 0 := by
    rw [hL v]
    exact hx v
  obtain ⟨u,hu,hdu⟩ := n6ResolventWeakLimit ιU d L pair dense x orth
  simp only [hd] at hdu
  exact first x (n6WeakKernelLimit D A ιH ιU adj u x hu hdu).1

#print axioms n6ResolventHarmonicLift
end Q484.PackSeven
