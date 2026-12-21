import Q484.Main.RationalRanks
namespace Q484.Rank
open scoped Classical
theorem actual39_decode {n m s : ℕ} (M : Fin s → Matrix (Fin n) (Fin m) ℚ) :
    ∃ e : Fin s → Fin n → Fin m → ℤ × ℕ,
      (∀ i u v, 0 < (e i u v).2) ∧
      let D := fun i => Matrix.of fun u v => ((e i u v).1 : ℚ) / ((e i u v).2 : ℚ)
      D = M ∧ effectiveSpaceRank D = effectiveSpaceRank M := by
  refine ⟨fun i u v => ((M i u v).num, (M i u v).den), fun i u v => (M i u v).den_pos, ?_⟩
  have h : (fun i => Matrix.of fun u v =>
      ((M i u v).num : ℚ) / ((M i u v).den : ℚ)) = M := by
    funext i
    ext u v
    exact Rat.num_div_den (M i u v)
  exact ⟨h, congrArg (fun N => effectiveSpaceRank N) h⟩
end Q484.Rank
