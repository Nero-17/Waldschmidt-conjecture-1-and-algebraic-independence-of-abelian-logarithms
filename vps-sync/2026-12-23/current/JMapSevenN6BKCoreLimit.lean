import JMapSevenN6ClosedGraphSolution

namespace Q484.Projection
open scoped InnerProductSpace

/-- All three terms pass to the limit together. Only the last component
vanishes on the restricted adjoint, so the constant is unchanged. -/
theorem n6BKCoreEnergy {α H U W : Type*}
    [NormedAddCommGroup H] [NormedAddCommGroup U] [NormedAddCommGroup W]
    (A : α → H) (B : α → U) (C : α → W) (c : ℝ) (M : ℕ)
    (bk : ∀ i, c * (M : ℝ) * ‖A i‖ ^ 2 ≤ ‖B i‖ ^ 2 + ‖C i‖ ^ 2)
    (y : H) (z : U)
    (approx : (y,z,(0 : W)) ∈ closure (Set.range fun i => (A i,B i,C i))) :
    c * (M : ℝ) * ‖y‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  let E : Set (H × U × W) := {p | c * (M : ℝ) * ‖p.1‖ ^ 2 ≤
    ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2}
  have closed : IsClosed E := by
    unfold E
    apply isClosed_le <;> fun_prop
  have core : Set.range (fun i => (A i,B i,C i)) ⊆ E := by
    rintro _ ⟨i,rfl⟩
    exact bk i
  have bound : c * (M : ℝ) * ‖y‖ ^ 2 ≤ ‖z‖ ^ 2 + ‖(0 : W)‖ ^ 2 :=
    closure_minimal core closed approx
  simpa using bound

/-- The joint graph density is required for every restricted adjoint pair.
The resulting operator solves the original relation and minimizes the norm. -/
theorem n6BKCoreLimit {α U H W : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W]
    (S : Submodule ℝ (WithLp 2 (U × H))) (hS : IsClosed (S : Set (WithLp 2 (U × H))))
    (K : Submodule ℝ H) (hK : IsClosed (K : Set H))
    (rangeK : ∀ p : WithLp 2 (U × H), p ∈ S → p.snd ∈ K)
    (c : ℝ) (M : ℕ) (hc : 0 < c) (hM : 0 < M)
    (A : α → H) (B : α → U) (C : α → W)
    (bk : ∀ i, c * (M : ℝ) * ‖A i‖ ^ 2 ≤ ‖B i‖ ^ 2 + ‖C i‖ ^ 2)
    (dense : ∀ y ∈ K, ∀ z : U, (∀ p ∈ S, ⟪y,p.snd⟫_ℝ = ⟪z,p.fst⟫_ℝ) →
      (y,z,(0 : W)) ∈ closure (Set.range fun i => (A i,B i,C i))) :
    (∀ y ∈ K, ∀ z : U, (∀ p ∈ S, ⟪y,p.snd⟫_ℝ = ⟪z,p.fst⟫_ℝ) →
      c * (M : ℝ) * ‖y‖ ^ 2 ≤ ‖z‖ ^ 2) ∧
    ∃ T : H →L[ℝ] U, T 0 = 0 ∧
      (∀ f : H, Real.sqrt (c * (M : ℝ)) * ‖T f‖ ≤ ‖f‖) ∧
      ∀ f ∈ K, WithLp.toLp 2 (T f,f) ∈ S ∧
        (∀ v : U, WithLp.toLp 2 (v,(0 : H)) ∈ S → ⟪T f,v⟫_ℝ = 0) ∧
        ∀ u : U, WithLp.toLp 2 (u,f) ∈ S →
          ‖T f‖ ≤ ‖u‖ ∧ ‖u‖ ^ 2 = ‖T f‖ ^ 2 + ‖u - T f‖ ^ 2 ∧
          (‖u‖ = ‖T f‖ ↔ u = T f) := by
  have energy (y : H) (hy : y ∈ K) (z : U)
      (adj : ∀ p ∈ S, ⟪y,p.snd⟫_ℝ = ⟪z,p.fst⟫_ℝ) :
      c * (M : ℝ) * ‖y‖ ^ 2 ≤ ‖z‖ ^ 2 :=
    n6BKCoreEnergy A B C c M bk y z (dense y hy z adj)
  exact ⟨energy,n6ClosedGraphSolution S hS K hK rangeK c M hc hM energy⟩

#print axioms n6BKCoreEnergy
#print axioms n6BKCoreLimit
end Q484.Projection
