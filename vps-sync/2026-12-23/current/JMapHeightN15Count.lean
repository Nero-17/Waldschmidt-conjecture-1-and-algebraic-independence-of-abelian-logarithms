import Q484.Quant.SymmetricRank
namespace Q484.Quant
open Q484.Main Q484.Stopping Module

theorem n15_full_count (n : ℕ) (T : Type) [Fintype T] [DecidableEq T]
    (r : ℕ) (hn : 0 < n + Fintype.card T) (hr : 2 ≤ r) :
    let k := (n + Fintype.card T) * r
    let d := 1 + (n + Fintype.card T) + (n + Fintype.card T)^2
    let u := Nat.choose (d + k - 1) k
    Fintype.card (Fin n ⊕ T) * r = k ∧ 0 < k ∧
    Fintype.card (Letter (Fin n ⊕ T)) = d ∧
    Fintype.card (Sym (Letter (Fin n ⊕ T)) k) = u ∧ 0 < u ∧
    finrank ℂ (equationSpace ℂ (symmetryForms (Letter (Fin n ⊕ T)) k)) ≤ u := by
  intro k d u
  have hd : Fintype.card (Letter (Fin n ⊕ T)) = d := by
    simp [Letter,d,pow_two,add_assoc]
  have hpos : 0 < d := by unfold d; omega
  refine ⟨by simp [k],Nat.mul_pos hn (by omega),hd,?_,?_,?_⟩
  · rw [Sym.card_sym_eq_choose,hd]
  · exact Nat.choose_pos (show k ≤ d + k - 1 by omega)
  · simpa only [u,d,Fintype.card_sum,Fintype.card_fin] using symmetric_rank (Fin n ⊕ T) k
end Q484.Quant
