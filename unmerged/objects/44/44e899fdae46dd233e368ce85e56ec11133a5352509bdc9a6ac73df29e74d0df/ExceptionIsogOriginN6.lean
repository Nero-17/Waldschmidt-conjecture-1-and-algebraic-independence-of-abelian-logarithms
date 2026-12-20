import Q484.Crystal.ExceptionPrimeBranches

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal

/-- Restrict 7.8 to the two selected lifts. The same endpoint map selects
the geometric classes and the de Rham operator families. -/
theorem exceptionIsogOriginN6 {K α κ γ F : Type} [Field K] [Field F]
    (k : Type) [Field k] [Algebra k K]
    (N : α → κ → Frame K) (E : α → WeierstrassCurve.Affine F)
    (cls : WeierstrassCurve.Affine F → γ) [DecidableEq α]
    (bound : ∀ e : Fin 2 → α, Function.Injective (cls ∘ E ∘ e) →
      (6 : Cardinal) ≤ Algebra.trdeg k (periodField k (endoEntries (N ∘ e)) Finset.univ) + 1) :
    ∀ i j, cls (E i) ≠ cls (E j) →
      (5 : Cardinal) ≤ Algebra.trdeg k (periodField k (endoEntries N) {i,j}) := by
  intro i j hij
  let e : Fin 2 → α := ![i,j]
  have hin : Function.Injective (cls ∘ E ∘ e) := by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hij h).elim
    · exact (hij h.symm).elim
    · rfl
  have he : periodField k (endoEntries (N ∘ e)) Finset.univ =
      periodField k (endoEntries N) {i,j} := by
    unfold periodField
    congr 1
    ext z
    simp [Fin.exists_fin_two, e, endoEntries, Function.comp_def]
  have low := bound e hin
  rw [he] at low
  by_contra! h
  have hf := h.trans (by exact_mod_cast (Cardinal.natCast_lt_aleph0 (n := 5)))
  rw [← Cardinal.cast_toNat_of_lt_aleph0 hf] at h low
  have aux : ∀ n : ℕ, n < 5 → 6 ≤ n + 1 → False := by omega
  exact aux _ (by exact_mod_cast h) (by exact_mod_cast low)

#print axioms exceptionIsogOriginN6
end Q484.Crystal
