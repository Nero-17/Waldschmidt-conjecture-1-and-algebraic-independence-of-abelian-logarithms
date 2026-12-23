import Mathlib

namespace Q484.PackSeven

variable {I E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : I → E →ₗ[ℝ] E) (B : Submodule ℝ E)

/- N6Kodaira 在 n6BlockHarmonicJet 的 finite 调用位使用下列有限维结论。
以实际升算子和初始有限维截面空间消去 A、B 及有限维假设。stable、approx
仍须由实际升降交换式和稠密性证明，curvature 与 closedSec 仍须几何输入。 -/
noncomputable def n6CreationLayer : ℕ → Submodule ℝ E
  | 0 => B
  | n + 1 => n6CreationLayer n ⊔ ⨆ i, (n6CreationLayer n).map (A i)

theorem n6CreationLayer_zero : n6CreationLayer A B 0 = B := rfl

theorem n6CreationLayer_succ (n : ℕ) :
    n6CreationLayer A B (n + 1) =
      n6CreationLayer A B n ⊔ ⨆ i, (n6CreationLayer A B n).map (A i) := rfl

theorem n6CreationLayer_mono : Monotone (n6CreationLayer A B) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [n6CreationLayer_succ]
  exact le_sup_left

theorem n6CreationLayer_map_le (i : I) (n : ℕ) :
    (n6CreationLayer A B n).map (A i) ≤ n6CreationLayer A B (n + 1) := by
  rw [n6CreationLayer_succ]
  exact le_trans (le_iSup (fun j => (n6CreationLayer A B n).map (A j)) i) le_sup_right

theorem n6CreationLayer_raise (i : I) (n : ℕ) {x : E} (hx : x ∈ n6CreationLayer A B n) :
    A i x ∈ n6CreationLayer A B (n + 1) :=
  n6CreationLayer_map_le A B i n ⟨x,hx,rfl⟩

theorem n6CreationLayer_finite [Fintype I] [FiniteDimensional ℝ B] (n : ℕ) :
    FiniteDimensional ℝ (n6CreationLayer A B n) := by
  induction n with
  | zero => rw [n6CreationLayer_zero]; infer_instance
  | succ n ih =>
    rw [n6CreationLayer_succ]
    letI : FiniteDimensional ℝ (n6CreationLayer A B n) := ih
    infer_instance

#print axioms n6CreationLayer_zero
#print axioms n6CreationLayer_succ
#print axioms n6CreationLayer_mono
#print axioms n6CreationLayer_map_le
#print axioms n6CreationLayer_raise
#print axioms n6CreationLayer_finite
end Q484.PackSeven
