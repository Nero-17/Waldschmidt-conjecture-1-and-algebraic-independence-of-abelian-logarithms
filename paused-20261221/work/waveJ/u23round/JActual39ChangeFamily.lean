import JActual39GanzRank
namespace Q484.Rank
open Module
variable {n m s t : ℕ}

theorem actual39_family_le (M : Fin s → Matrix (Fin n) (Fin m) ℚ)
    (N : Fin t → Matrix (Fin n) (Fin m) ℚ) :
    Submodule.span ℚ (Set.range fun j (z : Fin n × Fin m) => M j z.1 z.2) ≤
      Submodule.span ℚ (Set.range fun i (z : Fin n × Fin m) => N i z.1 z.2) ↔
    ∃ C : Matrix (Fin t) (Fin s) ℚ, ∀ j u v, M j u v = ∑ i, C i j * N i u v := by
  constructor
  · intro h
    have hc : ∀ j : Fin s, ∃ c : Fin t → ℚ,
        (∑ i, c i • (fun z : Fin n × Fin m => N i z.1 z.2)) =
          (fun z : Fin n × Fin m => M j z.1 z.2) := by
      intro j
      exact (Submodule.mem_span_range_iff_exists_fun ℚ).mp
        (h (Submodule.subset_span ⟨j,rfl⟩))
    choose c he using hc
    refine ⟨Matrix.of (fun i j => c j i),?_⟩
    intro j u v
    simpa only [Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (congrFun (he j) (u,v)).symm
  · rintro ⟨C,hC⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have he : (fun z : Fin n × Fin m => M j z.1 z.2) =
        ∑ i, C i j • (fun z : Fin n × Fin m => N i z.1 z.2) := by
      funext z
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hC j z.1 z.2
    change (fun z : Fin n × Fin m => M j z.1 z.2) ∈
      Submodule.span ℚ (Set.range fun i (z : Fin n × Fin m) => N i z.1 z.2)
    exact (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨fun i => C i j, he.symm⟩

theorem actual39_compare_family {V : Submodule ℚ (Fin n × Fin m → ℚ)}
    (q : Basis (Fin t) ℚ V) (M : Fin s → Matrix (Fin n) (Fin m) ℚ) :
    Submodule.span ℚ (Set.range fun j (z : Fin n × Fin m) => M j z.1 z.2) = V ↔
      (∃ C : Matrix (Fin t) (Fin s) ℚ, ∀ j u v, M j u v = ∑ i, C i j * ganzFamily q i u v) ∧
      (∃ B : Matrix (Fin s) (Fin t) ℚ, ∀ i u v, ganzFamily q i u v = ∑ j, B j i * M j u v) := by
  rw [← actual39_family_le M (ganzFamily q), ← actual39_family_le (ganzFamily q) M,
    ganzFamily_span q]
  exact ⟨fun h => ⟨h.le,h.ge⟩, fun h => le_antisymm h.1 h.2⟩

end Q484.Rank
