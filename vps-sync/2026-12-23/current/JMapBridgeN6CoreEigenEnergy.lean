import JMapBridgeN6CoreAdjointPairing
import Mathlib.Analysis.InnerProductSpace.l2Space

namespace Q484.Projection
open scoped InnerProductSpace

/- N6Kodaira, TeX 854. Apply this before forming the spectral energy
series and extracting the zero modes. Supply the actual core E, derivatives
D, formal adjoints A, the two isometric inclusions and the integration by
parts identity adj. The spectral construction must provide b and core
representatives e with he and the eigen-equations eigen for these same maps.
The vanishing of all derivatives below does not identify algebraic sections. -/
theorem n6CoreEigenEnergy {I E H U J : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (D A : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H)
    (ιU : E →ₗᵢ[ℝ] U)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (b : HilbertBasis J ℝ U) (e : J → E) (lam : J → ℝ)
    (he : ∀ n, ιU (e n) = b n)
    (eigen : ∀ n, (∑ i, A i (D i (e n))) = lam n • e n) :
    let d := fun u => n6CoreForm ιH (fun i => D i u)
    (∀ n, 0 ≤ lam n) ∧
    (∀ n u, ⟪d (e n), d u⟫_ℝ = lam n * ⟪b n, ιU u⟫_ℝ) ∧
    (∀ n, lam n = 0 → ∀ i, D i (e n) = 0) ∧
    ∀ n, ‖d (e n)‖ ^ 2 = lam n ∧ (∑ i, ‖D i (e n)‖ ^ 2) = lam n := by
  intro d
  have energy (n : J) (u : E) :
      ⟪d (e n), d u⟫_ℝ = lam n * ⟪b n, ιU u⟫_ℝ := by
    calc
      _ = ⟪n6CoreAdj A ιU (fun i => D i (e n)), ιU u⟫_ℝ :=
        (n6CoreAdjointPairing D A ιH ιU adj (fun i => D i (e n)) u).symm
      _ = _ := by
        unfold n6CoreAdj
        rw [eigen n, map_smul, he n, real_inner_smul_left]
  have diag (n : J) : ‖d (e n)‖ ^ 2 = lam n := by
    rw [← real_inner_self_eq_norm_sq, energy n (e n), he n,
      real_inner_self_eq_norm_sq, b.orthonormal.1 n, one_pow, mul_one]
  have components (n : J) : (∑ i, ‖D i (e n)‖ ^ 2) = lam n := by
    let idW : PiLp 2 (fun _ : I × I => E) →ₗᵢ[ℝ] PiLp 2 (fun _ : I × I => E) :=
      LinearIsometry.id
    exact (n6CoreTripleNorm D A ιH ιU idW (fun i => D i (e n))).1.symm.trans (diag n)
  refine ⟨fun n => (sq_nonneg _).trans_eq (diag n),energy,?_,fun n => ⟨diag n,components n⟩⟩
  intro n hn i
  have hi : ‖D i (e n)‖ ^ 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun j => ‖D j (e n)‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq ((components n).trans hn)
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (D i (e n))])

#print axioms n6CoreEigenEnergy
end Q484.Projection
