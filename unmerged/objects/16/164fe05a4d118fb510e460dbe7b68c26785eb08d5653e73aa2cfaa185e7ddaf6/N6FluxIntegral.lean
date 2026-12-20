import Q484.Spectral.ChamberLegFlux
import Q484.Spectral.LatticeFluxIntegrable
import Q484.Spectral.PlanarDirectionFlux

namespace Q484.Spectral
open Real MeasureTheory Q484.Tensor
open scoped Classical
noncomputable section
attribute [local instance] FixedPorts.positive

variable {r : ℕ} {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ)
    (origin : ℝ × ℝ) (i : J → Bool × ℝ → Fin r) (δ : ℝ) (R : ℕ)

def n6IncomingFlux (d : Bool × ℝ) : ℝ :=
  ∑ z : MeshInputLeg P i R d,
    (log (Fintype.card (ZMod (P R z.1).m) : ℝ) / log 2) *
    direction d (sweepSnap δ ((R:ℝ)⁻¹ • latticePoint x origin z.2.2.2.val))

theorem n6IncomingIntegrable (hi : ∀ e, Measurable (i e))
    (hs : ∀ a, (P R a).sites = (P 0 a).sites)
    (hm : ∀ a, (P R a).m = (P 0 a).m) (b : Bool) :
    Integrable (n6IncomingFlux P x origin i δ R) (directionBranch b) := by
  refine (latticeFluxIntegrable (μ:=directionBranch b) x origin R
    (fun a => (P 0 a).sites) (fun a => log ((P 0 a).m : ℝ) / log 2)
    direction (fun v => directionBranchIntegrable _ (fun t =>
      (direction_continuous t v).continuousOn) b) i hi δ).congr ?_
  refine Filter.Eventually.of_forall fun d => ?_
  exact (meshLegFlux P x origin i δ R d hs hm).trans
    (Finset.sum_congr rfl fun z _ => mul_comm _ _)

theorem n6FluxIntegral (hi : ∀ e, Measurable (i e))
    (hs : ∀ a, (P R a).sites = (P 0 a).sites)
    (hm : ∀ a, (P R a).m = (P 0 a).m) :
    chamberLegFlux P x origin i δ R =
      ((∫ θ in Set.Ioc (0:ℝ) π, n6IncomingFlux P x origin i δ R (true,θ)) +
       (∫ θ in Set.Ioc (0:ℝ) π, n6IncomingFlux P x origin i δ R (false,θ))) / 2 := by
  have h := n6IncomingIntegrable P x origin i δ R hi hs hm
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

#print axioms n6FluxIntegral
end
end Q484.Spectral
