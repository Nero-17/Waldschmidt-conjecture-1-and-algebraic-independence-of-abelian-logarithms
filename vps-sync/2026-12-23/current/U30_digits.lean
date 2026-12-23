import JATGAppDigits
namespace Q484.Perimeter.Digits1513
open scoped Classical

theorem u30_largest_layer (d : ℕ) :
    let layers := Finset.range (1 + d * (d-1)^2)
    let fiber := fun k : ℕ => Finset.univ.filter (fun x : Fin d → Fin d => energy x = k)
    ∃ k ∈ layers, (∀ j ∈ layers, (fiber j).card ≤ (fiber k).card) ∧
      d^d ≤ (1 + d * (d-1)^2) * (fiber k).card ∧
      Set.InjOn (fun x : Fin d → Fin d => encode x + 1) (fiber k : Set (Fin d → Fin d)) ∧
      ∀ x ∈ fiber k, 1 ≤ encode x + 1 ∧ encode x + 1 ≤ (2*d)^d := by
  intro layers fiber
  classical
  have inside (x : Fin d → Fin d) : energy x ∈ layers := by
    have h : energy x ≤ ∑ _ : Fin d, (d-1)^2 := by
      exact Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (by have := (x i).isLt; omega) _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    exact Finset.mem_range.mpr (by omega)
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image layers (fun j => (fiber j).card)
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  have count : d^d = ∑ j ∈ layers, (fiber j).card := by
    simp only [fiber, Finset.card_filter]
    rw [Finset.sum_comm]
    simp [inside]
  have inj : Function.Injective (@encode d) := by
    intro x y e
    have h := noCarry d d (fun i => (x i).val) (fun i => (y i).val) (fun i => (x i).val)
      (fun i => (x i).isLt) (fun i => (y i).isLt) (fun i => (x i).isLt)
      (show encode x + encode x = encode y + encode y by rw [e])
    funext i
    apply Fin.ext
    have := h i
    omega
  refine ⟨k,hk,hmax,?_,?_,?_⟩
  · calc
      d^d = ∑ j ∈ layers, (fiber j).card := count
      _ ≤ ∑ _j ∈ layers, (fiber k).card := Finset.sum_le_sum hmax
      _ = _ := by simp [layers]
  · intro x _ y _ e
    exact inj (Nat.add_right_cancel e)
  · intro x _
    exact ⟨by omega, Nat.succ_le_of_lt (code_lt d d (fun i => (x i).val) (fun i => (x i).isLt))⟩
end Q484.Perimeter.Digits1513
