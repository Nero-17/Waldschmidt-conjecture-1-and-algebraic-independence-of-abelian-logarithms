import Mathlib
namespace Q484.Local
variable {Row Grid : Type*} [Group Grid] {n : ℕ}
def fwRowLeft (v : Row ≃ (Fin (n+1) → Grid))
    (a : Fin (n+1) → Grid) : Equiv.Perm Row where
  toFun x := v.symm (fun i => a i * v x i)
  invFun x := v.symm (fun i => (a i)⁻¹ * v x i)
  left_inv x := by
    apply v.injective
    funext i
    simp
  right_inv x := by
    apply v.injective
    funext i
    simp
theorem fwRowLeft_apply (v : Row ≃ (Fin (n+1) → Grid))
    (a : Fin (n+1) → Grid) (x : Row) (i : Fin (n+1)) :
    v (fwRowLeft v a x) i = a i * v x i := by
  change v (v.symm (fun j => a j * v x j)) i = _
  rw [Equiv.apply_symm_apply]
theorem fwRowLeft_univ_filter_card [Fintype Row]
    (v : Row ≃ (Fin (n+1) → Grid)) (a : Fin (n+1) → Grid)
    (P : Row → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun x => P (fwRowLeft v a x))).card =
      (Finset.univ.filter P).card := by
  classical
  apply Finset.card_bij (fun x _ => fwRowLeft v a x)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  · intro x _ y _ h
    exact (fwRowLeft v a).injective h
  · intro y hy
    refine ⟨(fwRowLeft v a).symm y, ?_, (fwRowLeft v a).apply_symm_apply y⟩
    simpa using hy
theorem fwRowAverage [Fintype Row] [Nonempty Row] (v : Row ≃ (Fin (n+1) → Grid))
    (S : Finset (Fin (n+1) → Grid)) (P : Row → Prop) [DecidablePred P] (D : ℕ)
    (h : Fintype.card Row ≤ D * (Finset.univ.filter P).card) :
    ∃ x : Row, S.card ≤ D * (S.filter (fun a => P (fwRowLeft v a x))).card := by
  classical
  have hs : (∑ x : Row, (S.filter (fun a => P (fwRowLeft v a x))).card) =
      S.card * (Finset.univ.filter P).card := by
    calc
      _ = ∑ x : Row, ∑ a ∈ S, if P (fwRowLeft v a x) then 1 else 0 := by
        simp [Finset.sum_boole]
      _ = ∑ a ∈ S, (Finset.univ.filter (fun x => P (fwRowLeft v a x))).card := by
        rw [Finset.sum_comm]
        simp [Finset.sum_boole]
      _ = _ := by simp [fwRowLeft_univ_filter_card]
  by_contra! hn
  have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset Row).Nonempty)
    (fun x _ => hn x)
  rw [← Finset.mul_sum, hs, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
  have hu := Nat.mul_le_mul_left S.card h
  rw [mul_comm S.card (Fintype.card Row), mul_left_comm] at hu
  exact (not_lt_of_ge hu) hlt
end Q484.Local
