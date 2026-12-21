import JActualAppNextTargets

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Spectral Q484.Perimeter Q484.ExtensionsFull

theorem completeNetworkTransport (T : ImageTarget) (ht : T ∈ completeOrdinaryTargetsN6)
    {S V : Type} [Fintype S] (p : V → ℝ × ℝ) (output : S → V) (y : S → T.Y)
    (short : ∀ i j, T.dist (y i) (y j) ≤ cartesianLength (p (output i)) (p (output j))) :
    T.ordinary ∧ ∃ z : V → T.Y, z ∘ output = y ∧
      (∀ i j, T.dist (z i) (z j) ≤ cartesianLength (p i) (p j)) ∧
      ∀ (J : Type) [Fintype J] (edges : J → Finset (V × V))
        (D : J → Type) [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)],
        (∑ j, (Real.log (Fintype.card (D j) : ℝ) / Real.log 2) *
          ∑ e ∈ edges j, T.dist (z e.1) (z e.2)) ≤
        ∑ j, (Real.log (Fintype.card (D j) : ℝ) / Real.log 2) *
          ∑ e ∈ edges j, cartesianLength (p e.1) (p e.2) := by
  obtain ⟨m,c,n,metric,geo⟩ := ht.2
  have ext := Q484.Unnumbered.planeExtensionN6 T metric (Q484.Unnumbered.catPlaneN6 geo)
  obtain ⟨z,hz,bound⟩ := u28_network_restriction T ext p output y short
  refine ⟨ht.1,z,hz,bound,?_⟩
  intro J inst edges D fin ne
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun e _ => bound e.1 e.2) ?_
  have hcard : 1 ≤ (Fintype.card (D j) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card (D j) from Fintype.card_pos)
  exact div_nonneg (Real.log_nonneg hcard) (Real.log_nonneg (by norm_num))

end Q484.Unnumbered20
