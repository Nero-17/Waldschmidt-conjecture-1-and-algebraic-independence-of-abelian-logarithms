import Q484.Unnumbered.AppABridge

namespace Q484.Tensor
open Q484.Stopping Submodule Module

variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}

theorem sepSelectRows (a : Fin (n+1) → κ → ℤ)
    (h : ¬ LinearIndependent ℂ (fun i => integralForm ℂ (a i)))
    (s : Fin (n+1) → ℂ) :
    ∃ k ≤ n, ∃ (u : Fin k → Fin (n+1)) (c : Fin k → ℂ),
      LinearIndependent ℂ (fun i => integralForm ℂ (a (u i))) ∧
      ∀ j, ∑ i, c i * (a (u i) j : ℂ) = ∑ i, s i * (a i j : ℂ) := by
  let v := fun i => integralForm ℂ (a i)
  have hr : finrank ℂ (span ℂ (Set.range v)) ≤ n := by
    have h1 := finrank_range_le_card (R := ℂ) v
    have h2 : Fintype.card (Fin (n+1)) ≠ finrank ℂ (span ℂ (Set.range v)) :=
      fun he => h (linearIndependent_iff_card_eq_finrank_span.mpr he)
    change finrank ℂ (span ℂ (Set.range v)) ≤ Fintype.card (Fin (n+1)) at h1
    rw [Fintype.card_fin] at h1 h2
    omega
  obtain ⟨f,hf,hs,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range v)
  choose u hu using hf
  have hw : ∑ i, s i • v i ∈ span ℂ (Set.range f) := by
    rw [hs]
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨s,rfl⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
  refine ⟨_,hr,u,c,?_,?_⟩
  · change LinearIndependent ℂ (fun i => v (u i))
    simp_rw [hu]
    exact hi
  · intro j
    have he := LinearMap.congr_fun hc (Pi.single j 1)
    simp_rw [← hu] at he
    simpa [v,LinearMap.sum_apply,integralForm_apply,Pi.single_apply] using he

end Q484.Tensor
