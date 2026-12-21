import JWNSevenPaper

namespace Q484.Curve
variable {F K : Type*} [Field F] [Field K] [Algebra F K]

theorem n7_derivation_finrank_one (D : Derivation F K K) (t : K)
    (ht : D t = 1) (hz : ∀ E : Derivation F K K, E t = 0 → E = 0) :
    Module.finrank K (Derivation F K K) = 1 := by
  have hs : Submodule.span K ({D} : Set (Derivation F K K)) = ⊤ := by
    apply top_unique
    intro E _
    apply Submodule.mem_span_singleton.mpr
    refine ⟨E t, ?_⟩
    apply sub_eq_zero.mp
    apply hz
    change E t * D t - E t = 0
    rw [ht, mul_one, sub_self]
  have h : Module.finrank K (Submodule.span K ({D} : Set (Derivation F K K))) = 1 := by exact finrank_span_singleton (n7_normalized_derivation_ne_zero D t ht)
  rw [hs] at h
  simpa using h

theorem n7_row_eval_finrank_of_derivation_ext {ι ρ : Type*}
    (D : Derivation F K K) (t : K) (ht : D t = 1)
    (hz : ∀ E : Derivation F K K, E t = 0 → E = 0)
    (rows : ρ → ι → Module.Dual K (Derivation F K K)) :
    Module.finrank K (Submodule.span K (Set.range rows)) =
      Module.finrank K (Submodule.span K
        (Set.range (Matrix.of fun r p => rows r p D))) :=
  n7_normalized_row_eval_finrank (n7_derivation_finrank_one D t ht hz) D t ht rows

end Q484.Curve

