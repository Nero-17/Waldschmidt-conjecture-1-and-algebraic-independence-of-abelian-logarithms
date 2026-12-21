import JActual39GanzRank
import JActual39GridWitness
namespace Q484.Rank
open Module

theorem v10_choice {n m s : ℕ} (M : Fin s → Matrix (Fin n) (Fin m) ℚ) :
    let V := Submodule.span ℚ (Set.range fun i (z : Fin n × Fin m) => M i z.1 z.2)
    ∃ a : Fin (finrank ℚ V) → Fin s, Function.Injective a ∧
      LinearIndependent ℚ (fun i (z : Fin n × Fin m) => M (a i) z.1 z.2) ∧
      Submodule.span ℚ (Set.range fun i (z : Fin n × Fin m) => M (a i) z.1 z.2) = V ∧
      actual39_generic_rank (M ∘ a) = actual39_generic_rank M ∧
      (∀ {t : ℕ} (q : Basis (Fin t) ℚ V),
        actual39_generic_rank (M ∘ a) = actual39_generic_rank (ganzFamily q)) ∧
      (finrank ℚ V = 0 → actual39_generic_rank M = 0) ∧
      ∃ c : Fin (finrank ℚ V) → Fin (min n m + 1),
        (∑ i, ((c i).val : ℚ) • M (a i)).rank = actual39_generic_rank M := by
  classical
  intro V
  let f := fun i (z : Fin n × Fin m) => M i z.1 z.2
  obtain ⟨ι,a,ha,hs,hi⟩ := exists_linearIndependent' ℚ f
  letI : Fintype ι := Fintype.ofInjective a ha
  have hc : Fintype.card ι = finrank ℚ V := by
    change Fintype.card ι = finrank ℚ (Submodule.span ℚ (Set.range f))
    rw [← hs, finrank_span_eq_card hi]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let j := a ∘ e
  have hj : Submodule.span ℚ (Set.range ((f ∘ a) ∘ e)) = V := by
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
    exact hs
  have hr : actual39_generic_rank (M ∘ j) = matrixSpaceRank ℚ V := by
    rw [← actual39_generic_grid, effectiveSpaceRank_eq]
    exact congrArg (matrixSpaceRank ℚ) hj
  have hm : actual39_generic_rank M = matrixSpaceRank ℚ V := by
    rw [← actual39_generic_grid, effectiveSpaceRank_eq]
  refine ⟨j,ha.comp e.injective,hi.comp e e.injective,hj,hr.trans hm.symm,
    fun q => hr.trans (actual39_ganz_basis q).symm,?_,?_⟩
  · intro h0
    have hz : ∀ (d : ℕ), d = 0 → ∀ N : Fin d → Matrix (Fin n) (Fin m) ℚ,
        actual39_generic_rank N = 0 := by
      rintro _ rfl N
      exact actual39_ganz_zero N
    exact (hm.trans hr.symm).trans (hz _ h0 (M ∘ j))
  · obtain ⟨c,hc',_,_⟩ := actual39_grid_witness (M ∘ j)
    exact ⟨c,hc'.trans ((actual39_generic_grid _).trans (hr.trans hm.symm))⟩
end Q484.Rank
