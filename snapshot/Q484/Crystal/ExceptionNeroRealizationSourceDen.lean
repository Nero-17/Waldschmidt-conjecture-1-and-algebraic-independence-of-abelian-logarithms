import Q484.Crystal.ExceptionNeroRealizationSource

namespace Q484.Crystal.NeroFirstCopy
open Filter

theorem sourceDen {I : Type} [Fintype I]
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ) {den : ℕ} (hd : 0 < den) :
    ∀ᶠ l : ℕ in atTop, ∀ [Fact l.Prime], (den : ZMod l) ≠ 0 ∧
      ∀ a i j, ((B a i j).den : ZMod l) ≠ 0 ∧ (((B a)⁻¹ i j).den : ZMod l) ≠ 0 := by
  have large (A : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ) :
      ∀ᶠ l : ℕ in atTop, ∀ a i j, (A a i j).den < l :=
    eventually_all.mpr fun a => eventually_all.mpr fun i =>
      eventually_all.mpr fun j => eventually_gt_atTop _
  filter_upwards [eventually_gt_atTop den,large B,large (fun a => (B a)⁻¹)] with l hl hb hi
  intro inst
  have nz {n : ℕ} (hn : 0 < n) (h : n < l) : (n : ZMod l) ≠ 0 := fun he =>
    (Nat.not_le.mpr h) (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff (ZMod l) l _).mp he))
  exact ⟨nz hd hl,fun a i j => ⟨nz (B a i j).den_pos (hb a i j),
    nz ((B a)⁻¹ i j).den_pos (hi a i j)⟩⟩

end Q484.Crystal.NeroFirstCopy
