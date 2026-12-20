import Q484.Projection.GGKCoefficients
import Q484.AddChange.LetterSum

namespace Q484.QuantTheta
open Q484.Local Q484.Projection MvPolynomial

theorem fixedTowerZ {K I T J : Type} [Field K] [NumberField K] [Finite T] [Finite J]
    (W : T → J → MvPolynomial I K) :
    ∃ (b : ℕ) (G : ℝ), 0 ≤ G ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      let Z := fun t j => MvPolynomial.map (algebraMap K F) (W t j)
      (∀ t j, (Z t j).totalDegree ≤ b) ∧
      jointEnvelope (K := F) (fun z => ∃ t j a, (Z t j).coeff a = z) G ∧
      (∀ (φ : F →+* ℂ) t j a, ‖φ ((Z t j).coeff a)‖ ≤ Real.exp G) := by
  classical
  let P := fun w : T × J => W w.1 w.2
  obtain ⟨b,hb⟩ := (Set.finite_range (fun w => (P w).totalDegree)).bddAbove
  obtain ⟨H,hH,hjoint⟩ := ggkCoefficients P
  let f := fun t : (K →+* ℂ) × (Σ w : T × J, ↥(P w).support) =>
    ‖t.1 ((P t.2.1).coeff t.2.2.val)‖
  obtain ⟨M,hM⟩ := (Set.finite_range f).bddAbove
  refine ⟨b, max H M, hH.trans (le_max_left _ _), ?_⟩
  intro F _ _ _ Z
  refine ⟨?_, (hjoint F).mono ?_ (le_max_left _ _), ?_⟩
  · intro t j
    unfold Z totalDegree
    rw [support_map_of_injective (W t j) (algebraMap K F).injective]
    exact hb ⟨(t,j), rfl⟩
  · rintro _ ⟨t,j,a,rfl⟩
    exact ⟨(t,j),a,rfl⟩
  · intro φ t j a
    unfold Z
    rw [coeff_map]
    by_cases ha : a ∈ (W t j).support
    · have h := hM (show f (φ.comp (algebraMap K F), ⟨(t,j), ⟨a,ha⟩⟩) ∈ Set.range f from ⟨_,rfl⟩)
      exact h.trans ((le_max_right H M).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
    · rw [notMem_support_iff.mp ha, map_zero, map_zero, norm_zero]
      exact (Real.exp_pos _).le

end Q484.QuantTheta

