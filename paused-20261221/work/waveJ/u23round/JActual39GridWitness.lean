import Q484.Main.RationalRanks
namespace Q484.Rank
theorem actual39_grid_witness {s n m : ℕ}
    (M : Fin s → Matrix (Fin n) (Fin m) ℚ) :
    ∃ c : Fin s → Fin (min n m + 1),
      (∑ i, ((c i).val : ℚ) • M i).rank = effectiveSpaceRank M ∧
      (∑ i, ((c i).val : ℚ) • M i).rank = matrixSpaceRank ℚ
        (Submodule.span ℚ (Set.range fun i (z : Fin n × Fin m) => M i z.1 z.2)) ∧
      (Finset.univ : Finset (Fin s → Fin (min n m + 1))).card =
        (min n m + 1) ^ s := by
  have hne : (Finset.univ : Finset (Fin s → Fin (min n m + 1))).Nonempty :=
    ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨c,_,hc⟩ := Finset.exists_mem_eq_sup Finset.univ hne
    (fun c : Fin s → Fin (min n m + 1) => effectiveRank (∑ i, ((c i).val : ℚ) • M i))
  change effectiveSpaceRank M = effectiveRank (∑ i, ((c i).val : ℚ) • M i) at hc
  rw [effectiveRank_eq] at hc
  refine ⟨c,hc.symm,hc.symm.trans (effectiveSpaceRank_eq M),?_⟩
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
end Q484.Rank
