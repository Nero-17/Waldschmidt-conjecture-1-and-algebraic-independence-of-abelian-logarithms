import JActualAppNextTargets
import U28Inject
namespace Q484.Unnumbered20
open Q484.Tensor Q484.Spectral Q484.Perimeter Q484.ExtensionsFull

theorem transportedNetworkBudget1431 (targets : Set ImageTarget)
    (hsub : targets ⊆ completeOrdinaryTargetsN6) (terminal : n6BoundaryIntegral targets)
    (T U : ImageTarget) (hU : U ∈ targets) [MetricSpace T.Y] [MetricSpace U.Y]
    (mt : ∀ a b, T.dist a b = dist a b) (mu : ∀ a b, U.dist a b = dist a b)
    {S V : Type} [Fintype S] (x : V → ℝ × ℝ) (output : S → V)
    (q : S → T.Y) (p : S → U.Y) (hq : Function.Injective q)
    (h : ∀ i j, U.dist (p i) (p j) = T.dist (q i) (q j))
    (short : ∀ i j, T.dist (q i) (q j) ≤ cartesianLength (x (output i)) (x (output j))) :
    fixedTerminalFlux targets ∧ U.ordinary ∧ ∃ z : V → U.Y, z ∘ output = p ∧
      Function.Injective (z ∘ output) ∧
      ∀ (J : Type) [Fintype J] (D : J → Type) [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]
        (edges : J → Finset (V × V)),
      (∑ j, (Real.log (Fintype.card (D j) : ℝ) / Real.log 2) *
        ∑ e ∈ edges j, U.dist (z e.1) (z e.2)) ≤
        ∑ j, (Real.log (Fintype.card (D j) : ℝ) / Real.log 2) *
          ∑ e ∈ edges j, cartesianLength (x e.1) (x e.2) := by
  have hp : Function.Injective p :=
    (u28_injective_placement (T := T) (U := U) mt mu h).mpr hq
  obtain ⟨flux, ordinary, z, hz, hw⟩ :=
    weightedAuxiliaryExtensionN6 targets hsub terminal U hU x output p
      (fun i j => (h i j).trans_le (short i j))
  refine ⟨flux, ordinary, z, hz, by rw [hz]; exact hp, ?_⟩
  intro J inst D fin ne edges
  refine Finset.sum_le_sum fun j _ => ?_
  have hcard : 1 ≤ (Fintype.card (D j) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card (D j) from Fintype.card_pos)
  rw [Finset.mul_sum, Finset.mul_sum]
  exact hw (edges j) (fun _ => Real.log (Fintype.card (D j) : ℝ) / Real.log 2)
    (fun _ _ => div_nonneg (Real.log_nonneg hcard) (Real.log_nonneg (by norm_num)))

end Q484.Unnumbered20
