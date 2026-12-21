import Q484.Main.RationalRanks
namespace Q484.Rank
theorem actual39_descent {K I J S : Type} [Field K] [CharZero K]
    (f : J → I → K) (P : S → I → ℚ)
    (hf : ∀ j, f j ∈ Submodule.span K
      (Set.range (fun s z => algebraMap ℚ K (P s z))))
    (hp : ∀ s, (fun z => algebraMap ℚ K (P s z)) ∈ Submodule.span K (Set.range f)) :
    Submodule.span ℚ (Set.range P) = rationalPart (Submodule.span K (Set.range f)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact hp s
  intro y hy
  obtain ⟨l,hl⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ K).injective)
  have hle : Submodule.span K (Set.range f) ≤ Submodule.span K
      (Set.range (fun s z => algebraMap ℚ K (P s z))) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hf j
  have hproj (v : I → K)
      (hv : v ∈ Submodule.span K (Set.range (fun s z => algebraMap ℚ K (P s z)))) :
      ∀ a : K, (fun z => l (a * v z)) ∈ Submodule.span ℚ (Set.range P) := by
    induction hv using Submodule.span_induction with
    | mem v h =>
      obtain ⟨s,rfl⟩ := h
      intro a
      have he : (fun z => l (a * algebraMap ℚ K (P s z))) = l a • P s := by
        funext z
        rw [mul_comm, ← Algebra.smul_def, map_smul, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, mul_comm]
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s,rfl⟩)
    | zero =>
      intro a
      simp only [Pi.zero_apply, mul_zero, map_zero]
      exact (Submodule.span ℚ (Set.range P)).zero_mem
    | add v w _ _ hv hw =>
      intro a
      have he : (fun z => l (a * (v + w) z)) =
          (fun z => l (a * v z)) + (fun z => l (a * w z)) := by
        funext z
        simp only [Pi.add_apply, mul_add, map_add]
      rw [he]
      exact (Submodule.span ℚ (Set.range P)).add_mem (hv a) (hw a)
    | smul b v _ hv =>
      intro a
      simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hv (a * b)
  have h := hproj (fun z => algebraMap ℚ K (y z)) (hle hy) 1
  have he (x : ℚ) : l (algebraMap ℚ K x) = x := LinearMap.congr_fun hl x
  simpa only [one_mul, he] using h
end Q484.Rank
