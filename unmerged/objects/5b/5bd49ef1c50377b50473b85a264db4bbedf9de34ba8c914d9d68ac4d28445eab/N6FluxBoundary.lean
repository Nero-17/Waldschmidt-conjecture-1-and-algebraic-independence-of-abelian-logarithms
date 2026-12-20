import Q484.Spectral.UnitTerminalFlux
import Q484.Spectral.N6FluxIntegral
namespace Q484.Spectral
open Real Filter Topology MeasureTheory Q484.Tensor
open scoped Classical
noncomputable section
attribute [local instance] FixedPorts.positive

variable {r : ℕ} {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ)
    (origin : ℝ × ℝ) (i : J → Bool × ℝ → Fin r) (δ : ℝ) (R : ℕ)

theorem n6LayerIntegrable (hi : ∀ e, Measurable (i e)) (b : Bool) :
    Integrable (n6IncomingFlux P x origin i δ R) (directionBranch b) := by
  refine (latticeFluxIntegrable (μ:=directionBranch b) x origin R
    (fun a => (P R a).sites) (fun a => log ((P R a).m : ℝ) / log 2)
    direction (fun v => directionBranchIntegrable _ (fun t =>
      (direction_continuous t v).continuousOn) b) i hi δ).congr ?_
  refine Filter.Eventually.of_forall fun d => ?_
  unfold n6IncomingFlux
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, ZMod.card]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  rw [← Finset.sum_attach ((P R a).sites.erase (i a d))]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_attach (freeChecks R (P R a).sites j.val)]
  exact Finset.sum_congr rfl fun y _ => mul_comm _ _

theorem n6LayerIntegral (hi : ∀ e, Measurable (i e)) :
    chamberLegFlux P x origin i δ R =
      ((∫ θ in Set.Ioc (0:ℝ) π, n6IncomingFlux P x origin i δ R (true,θ)) +
       (∫ θ in Set.Ioc (0:ℝ) π, n6IncomingFlux P x origin i δ R (false,θ))) / 2 := by
  have h := n6LayerIntegrable P x origin i δ R hi
  have branch (b : Bool) :
      (∫ d, n6IncomingFlux P x origin i δ R d ∂directionBranch b) =
      ∫ θ in Set.Ioc (0:ℝ) π, n6IncomingFlux P x origin i δ R (b,θ) :=
    integral_map (φ:=fun θ : ℝ => (b,θ)) (by fun_prop) (h b).aestronglyMeasurable
  calc
    _ = ∫ d, n6IncomingFlux P x origin i δ R d ∂directionMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun d => Finset.sum_congr rfl fun z _ => mul_comm _ _
    _ = _ := by
      unfold directionMeasure
      rw [integral_smul_measure, integral_add_measure (h true) (h false), branch, branch]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
      ring

def n6BoundaryIntegral (targets : Set ImageTarget) : Prop :=
  ∀ {r : ℕ} [Nontrivial (Fin r)] {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (i : J → Bool × ℝ → Fin r) {δ : ℝ} (hδ : 0 < δ)
    (H : MeshChamberData P x direction i), (∀ e, Measurable (i e)) →
    (∀ v ∈ directionWalls x, v ≠ 0) →
    (∀ d e, (∀ v ∈ directionWalls x, direction d v ≠ 0) →
      (∀ v ∈ directionWalls x, direction e v ≠ 0) →
      (∀ v ∈ directionWalls x, direction d v < 0 ↔ direction e v < 0) →
      (fun a => i a d) = fun a => i a e) →
    ∀ (N h : ℕ → ℕ) (rate cost : ℕ → ℝ) (C : ℝ),
    unitTerminalSequence targets H origin hδ N h rate cost C →
    ∃ loss : ℕ → ℝ, Tendsto (fun R => loss R / N R) atTop (𝓝 0) ∧
      ∀ᶠ R in atTop, 
      ((∫ θ in Set.Ioc (0:ℝ) π, n6IncomingFlux P x origin i δ R (true,θ)) +
       (∫ θ in Set.Ioc (0:ℝ) π, n6IncomingFlux P x origin i δ R (false,θ))) / 2 ≤ cost R + loss R

theorem n6FluxBoundary {targets : Set ImageTarget}
    (boundary : n6BoundaryIntegral targets) : unitTerminalFlux targets := by
  intro r _ J _ P x origin i δ hδ H hi hv hc N h rate cost C seq
  obtain ⟨loss,small,bound⟩ := boundary P x origin i hδ H hi hv hc N h rate cost C seq
  refine ⟨loss,small,?_⟩
  filter_upwards [bound] with R hR
  rw [n6LayerIntegral P x origin i δ R hi]
  exact hR

#print axioms n6FluxBoundary
end
end Q484.Spectral

