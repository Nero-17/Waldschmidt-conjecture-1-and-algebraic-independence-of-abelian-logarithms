import Q484.ChartPhysical.MixedMass

namespace Q484.QuantTheta
open Q484.ChartPhysical Q484.Smooth MvPolynomial
open scoped Classical
set_option maxHeartbeats 1800000

theorem fieldBudget {K : Type} [Field K] [NumberField K] {σ : Type} [Fintype σ]
    {n dim : ℕ} {T : Type} (e : Fin dim ≃ Fin n ⊕ T) (P : Fin n → σ → MvPolynomial σ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ d : ℕ, ∀ {F : Type} [Field F] [Algebra K F],
      (∀ τ : F →+* ℂ, ∀ r t, simplexMass (MvPolynomial.map τ (mixedFullField e P r t)) ≤ B) ∧
      (∀ r t, (mixedFullField (F := F) e P r t).totalDegree ≤ d) := by
  let p := fun x : Fin dim × (Unit ⊕ (Option (Fin dim) × σ)) =>
    mixedFullField (F := K) e P x.1 x.2
  let b := fun x : (K →+* ℂ) × Fin dim × (Unit ⊕ (Option (Fin dim) × σ)) =>
    simplexMass (MvPolynomial.map x.1 (p x.2))
  obtain ⟨B,hB⟩ := (Set.finite_range b).bddAbove
  refine ⟨max 0 B, le_max_left _ _, Finset.univ.sup (fun x => (p x).totalDegree), ?_⟩
  intro F _ _
  have hm (i : Fin dim) (j : Unit ⊕ (Option (Fin dim) × σ)) :
      mixedFullField (F := F) e P i j = MvPolynomial.map (algebraMap K F) (p (i,j)) := by
    rcases j with _ | ⟨(_ | l),j⟩
    · simp [p,mixedFullField]
    · simp only [p,mixedFullField]
      cases e i with
      | inr _ => simp
      | inl r =>
        simp only [Sum.elim_inl]
        induction P r j using MvPolynomial.induction_on with
        | C a => simp
        | add q r hq hr => simp only [map_add,hq,hr]
        | mul_X q r hq => simp only [map_mul,map_X,rename_X,hq]
    · simp [p,mixedFullField]
  constructor
  · intro τ i j
    rw [hm, map_map]
    exact (hB (Set.mem_range_self (f := b) (τ.comp (algebraMap K F),i,j))).trans (le_max_right _ _)
  · intro i j
    rw [hm]
    simp only [totalDegree, support_map_of_injective _ (algebraMap K F).injective]
    exact Finset.le_sup (f := fun x => (p x).totalDegree) (Finset.mem_univ (i,j))

#print axioms fieldBudget
end Q484.QuantTheta
