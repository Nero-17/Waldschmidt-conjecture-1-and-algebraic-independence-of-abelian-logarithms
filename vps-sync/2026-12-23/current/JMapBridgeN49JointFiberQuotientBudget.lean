import N49FiberDimension
import N49ProjectionBudget

namespace Q484.Curve
open Module Submodule

-- N49Incidence 在 TeX 4642–4662 对每个曲线点取实际喷射行空间 S，
-- 用实际维数消去 a、s，以截断秩消去 r，以缺块估计提供 cost。
-- 此处只识别集合纤维；概形同构及投影维数界仍在主卡证明。
theorem n49JointFiberQuotientBudget {J K : Type*} [Fintype J] [Field K]
    (V : J → Type*) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    [∀ j, FiniteDimensional K (V j)] (S : ∀ j, Submodule K (V j))
    (s r a : J → ℕ) (m n : ℕ)
    (hs : ∀ j, finrank K (S j) = s j) (ha : ∀ j, finrank K (V j) = a j)
    (hr : ∀ j, r j = min (a j) (m * n)) :
    let P := fun j => {W : Submodule K (V j) // S j ≤ W ∧ finrank K W = r j}
    let Q := fun j => {U : Submodule K (V j ⧸ S j) // finrank K U = r j - s j}
    ((∃ j, r j < s j) → IsEmpty (∀ j, P j)) ∧
    ((∀ j, s j ≤ r j) →
      (∃ e : (∀ j, P j) ≃ (∀ j, Q j),
        (∀ W j, (e W j).val = (W j).val.map (S j).mkQ) ∧
        (∀ U j, (e.symm U j).val = (U j).val.comap (S j).mkQ)) ∧
      ((2 ≤ ∑ j, s j * (a j - r j)) →
        1 + (∑ j, (r j - s j) * (finrank K (V j ⧸ S j) - (r j - s j))) <
          ∑ j, r j * (a j - r j))) := by
  intro P Q
  have bound (j : J) : r j ≤ a j := (hr j).trans_le (min_le_left _ _)
  have block := fun j => n49_fiber_dimension (S j) (s j) (r j) (a j)
    (hs j) (ha j) (bound j)
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨fun W => ((block j).1 hj).false (W j)⟩
  intro h
  have good := fun j => (block j).2 (h j)
  constructor
  · choose e he using fun j => (good j).1
    let E : (∀ j, P j) ≃ (∀ j, Q j) :=
      { toFun := fun W j => e j (W j)
        invFun := fun U j => (e j).symm (U j)
        left_inv := fun W => funext fun j => (e j).symm_apply_apply (W j)
        right_inv := fun U => funext fun j => (e j).apply_symm_apply (U j) }
    exact ⟨E, fun W j => (he j).1 (W j), fun U j => (he j).2 (U j)⟩
  · intro cost
    have diff (j : J) : finrank K (V j ⧸ S j) - (r j - s j) = a j - r j := by
      rw [(good j).2.1, (good j).2.2.1]
    simp only [diff]
    exact Q484.n49ProjectionBudget Finset.univ s r a (fun j _ => h j)
      (fun j _ => bound j) cost

end Q484.Curve
