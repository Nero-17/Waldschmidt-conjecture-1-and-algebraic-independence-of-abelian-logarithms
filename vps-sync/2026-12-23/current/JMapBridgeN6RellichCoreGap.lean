import JMapBridgeN6RellichApproximation
import JMapBridgeN6WeakKernelLimit
import JMapBridgeN6CompactUnitGap
import JMapBridgeN6OrthogonalGapLift
import JMapBridgeN6CoreGraphClosure

namespace Q484.PackSeven
open Q484.Projection Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 2400000

/- N6Kodaira, TeX 854–868. At n6RegularizedJetOperator use vectors i =
   ιU (w i) and substitute the returned Cgap, P, proj and gap. The actual
   closed sections and basisRep, the core adjoint formula, density of the
   adjoint span on the complement and the finite-dimensional chart
   approximations must be supplied for these same geometric embeddings. -/
theorem n6RellichCoreGap {I E H U : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (D A : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H) (ιU : E →ₗᵢ[ℝ] U)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    {m : ℕ} (w : Fin m → E) (closed : ∀ j i, D j (w i) = 0)
    (dense : ((Submodule.span ℝ (Set.range fun i => ιU (w i)))ᗮ : Set U) ⊆
      closure ((Submodule.span ℝ (Set.range fun p : I × E => ιU (A p.1 p.2))) : Set U))
    (approx : ∀ ε : ℝ, 0 < ε → ∃ (L : Submodule ℝ U) (F : E → U),
      FiniteDimensional ℝ L ∧ (∀ u, F u ∈ L) ∧
      ∀ u, ‖ιU u - F u‖ ≤ ε * (‖u‖ + ‖n6CoreForm ιH (fun i => D i u)‖)) :
    ∃ Cgap : ℝ, 0 < Cgap ∧ ∃ P : U →L[ℝ] U,
      (∀ u : E, P (ιU u) ∈ Submodule.span ℝ (Set.range fun i => ιU (w i))) ∧
      (∀ u : E, ‖ιU u - P (ιU u)‖ ≤ Cgap * ‖n6CoreForm ιH (fun i => D i u)‖) := by
  classical
  let vectors := fun i => ιU (w i)
  let L := Submodule.span ℝ (Set.range vectors)
  letI : FiniteDimensional ℝ L := Module.Finite.span_of_finite ℝ (Set.finite_range vectors)
  let d : E →ₗ[ℝ] H := (n6GraphFormMap ιH).comp (LinearMap.pi D)
  let S := {u : E | ‖u‖ = 1 ∧ ιU u ∈ Lᗮ ∧ ‖d u‖ ≤ 1}
  have compact : IsCompact (closure (ιU '' S)) :=
    (n6RellichApproximation d ιU approx).2.2 S (fun _ hu => ⟨hu.1.le,hu.2.2⟩)
  have kernel : ∀ (u : ℕ → E) (x : U), (∀ n, u n ∈ S) →
      Tendsto (fun n => ιU (u n)) atTop (𝓝 x) →
      Tendsto (fun n => d (u n)) atTop (𝓝 0) → x ∈ L := by
    intro u x _ hx hd
    exact (n6WeakKernelLimit D A ιH ιU adj u x hx hd).2 L L.closed_of_finiteDimensional dense
  obtain ⟨C,hC,estimate⟩ := n6CompactUnitGap ιU d L compact kernel
  refine ⟨C,hC,n6OrthogonalGapLift D ιH ιU C vectors w (fun _ => rfl) closed ?_⟩
  intro u hu
  apply estimate u
  apply (Submodule.mem_orthogonal L _).mpr
  intro y hy
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (show y ∈ Submodule.span ℝ (Set.range vectors) from hy)
  rw [← hc, sum_inner]
  exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_left, hu i, mul_zero]

#print axioms n6RellichCoreGap
end Q484.PackSeven
