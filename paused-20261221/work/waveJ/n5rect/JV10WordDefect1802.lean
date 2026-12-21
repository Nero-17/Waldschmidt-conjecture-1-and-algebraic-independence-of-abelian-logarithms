import JV10ShiftWord1720
namespace Q484.Tensor
open Module

theorem productDefect1802 {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A B C D : Module.End K V) :
    finrank K (LinearMap.range (A * C - B * D)) ≤
      finrank K (LinearMap.range (A - B)) + finrank K (LinearMap.range (C - D)) := by
  let U := LinearMap.range (A - B)
  let W := LinearMap.range (B * (C - D))
  have hsub : LinearMap.range (A * C - B * D) ≤ U ⊔ W := by
    rintro _ ⟨x,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_,⟨C x,rfl⟩,_,⟨x,rfl⟩,?_⟩
    simp only [LinearMap.sub_apply,mul_apply_eq_comp,map_sub]
    abel
  have hk : LinearMap.ker (C - D) ≤ LinearMap.ker (B * (C - D)) := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    change B ((C - D) x) = 0
    rw [LinearMap.mem_ker.mp hx,map_zero]
  have hw : finrank K W ≤ finrank K (LinearMap.range (C - D)) := by
    have h₁ := Submodule.finrank_mono hk
    have h₂ := (C - D).finrank_range_add_finrank_ker
    have h₃ := (B * (C - D)).finrank_range_add_finrank_ker
    unfold W
    omega
  refine (Submodule.finrank_mono hsub).trans ?_
  exact ((Nat.le_add_right _ _).trans
    (Submodule.finrank_sup_add_finrank_inf_eq U W).le).trans (Nat.add_le_add_left hw _)

theorem boxWordDefect1802 {K E Register Shift : Type*}
    [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (box : Submodule K E) (c d : Bool → Module.End K box)
    (s t : Register → Shift → Module.End K box)
    (word : List (Bool ⊕ (Register × Shift))) :
    finrank K (LinearMap.range (boxWord1712 box c s word - boxWord1712 box d t word)) ≤
      (word.map (fun j => finrank K (LinearMap.range
        (Sum.elim c (fun u : Register × Shift => s u.1 u.2) j -
         Sum.elim d (fun u : Register × Shift => t u.1 u.2) j)))).sum := by
  induction word with
  | nil =>
    change finrank K (LinearMap.range ((1 : Module.End K box) - 1)) ≤ 0
    have hzero : LinearMap.range ((1 : Module.End K box) - 1) ≤
        (⊥ : Submodule K box) := by
      rintro _ ⟨x,rfl⟩
      change ((1 : Module.End K box) - 1) x = 0
      simp
    exact (Submodule.finrank_mono hzero).trans (by simp)
  | cons j word ih =>
    simp only [boxWord1712,List.map_cons,List.prod_cons,List.sum_cons] at ih ⊢
    exact (productDefect1802 _ _ _ _).trans (Nat.add_le_add_left ih _)
end Q484.Tensor
