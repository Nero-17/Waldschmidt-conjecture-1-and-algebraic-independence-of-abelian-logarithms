import JVNSevenPaper
namespace Q484.Curve
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
set_option maxHeartbeats 800000 in
theorem n7_row_eval_span_finrank
    {ι ρ : Type*} (hd : Module.finrank K V = 1)
    (D : V) (hD : D ≠ 0)
    (rows : ρ → ι → Module.Dual K V) :
    Module.finrank K (Submodule.span K (Set.range rows)) =
      Module.finrank K (Submodule.span K
        (Set.range (fun r p => rows r p D))) := by
  let e := n7_row_eval_linear K ι D
  have hi : Function.Injective e :=
    n7_row_eval_linear_injective ι hd D hD
  have hm : (Submodule.span K (Set.range rows)).map e =
      Submodule.span K (Set.range (fun r p => rows r p D)) := by
    rw [Submodule.map_span, ← Set.range_comp] <;> rfl
  rw [← hm]
  exact (Submodule.equivMapOfInjective e hi
    (Submodule.span K (Set.range rows))).finrank_eq

theorem n7_row_eval_matrix_finrank
    {ι ρ : Type*} (hd : Module.finrank K V = 1)
    (D : V) (hD : D ≠ 0)
    (rows : ρ → ι → Module.Dual K V) :
    Module.finrank K (Submodule.span K (Set.range rows)) =
      Module.finrank K (Submodule.span K
        (Set.range (Matrix.of fun r p => rows r p D))) := by
  exact n7_row_eval_span_finrank hd D hD rows

variable {F : Type*} [Field F] [Algebra F K]
theorem n7_normalized_derivation_ne_zero (D : Derivation F K K) (t : K)
    (ht : D t = 1) : D ≠ 0 := by
  intro h
  subst D
  exact zero_ne_one (show (0 : K) = 1 from ht)

theorem n7_normalized_row_eval_finrank {ι ρ : Type*}
    (hd : Module.finrank K (Derivation F K K) = 1)
    (D : Derivation F K K) (t : K) (ht : D t = 1)
    (rows : ρ → ι → Module.Dual K (Derivation F K K)) :
    Module.finrank K (Submodule.span K (Set.range rows)) =
      Module.finrank K (Submodule.span K
        (Set.range (Matrix.of fun r p => rows r p D))) :=
  n7_row_eval_matrix_finrank hd D (n7_normalized_derivation_ne_zero D t ht) rows
end Q484.Curve
