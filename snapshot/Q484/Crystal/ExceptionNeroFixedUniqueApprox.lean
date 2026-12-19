import Q484.Criterion.DenseWeights

namespace Q484.Crystal.NeroFirstCopy

theorem fixedUniqueApprox {L U I V : Type*} [Field L] [NormedField U]
    {K : V → Type*} [∀ v, NormedField (K v)]
    (σ : L →+* U) (hd : DenseRange σ)
    (ρ : ∀ v, U → K v) (hρ : ∀ v, Isometry (ρ v))
    (Γ : I → U) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ : I → L, ∀ v i, ‖ρ v (σ (γ i)) - ρ v (Γ i)‖ < ε := by
  obtain ⟨γ, hγ⟩ := Q484.Criterion.exists_dense_weights σ hd Γ
    (fun _ => ε) (fun _ => hε)
  refine ⟨γ, fun v i => ?_⟩
  rw [← dist_eq_norm, (hρ v).dist_eq, dist_eq_norm]
  exact hγ i

#print axioms fixedUniqueApprox
end Q484.Crystal.NeroFirstCopy
