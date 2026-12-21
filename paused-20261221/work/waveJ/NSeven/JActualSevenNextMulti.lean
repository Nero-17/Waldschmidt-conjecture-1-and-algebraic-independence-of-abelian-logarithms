import Mathlib
namespace Q484

theorem seven_rank_bad_rows {I C K : Type*} [Fintype I] [Fintype C] [Field K]
    (M : Matrix I C K) (bad : Finset I) (h : ∀ i, i ∉ bad → ∀ j, M i j = 0) :
    M.rank ≤ bad.card := by
  classical
  let A : Matrix I ↥bad K := Matrix.of fun i k => if i = k.val then 1 else 0
  let B : Matrix ↥bad C K := Matrix.of fun k j => M k.val j
  have he : M = A * B := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i ∈ bad
    · let k : ↥bad := ⟨i, hi⟩
      rw [Finset.sum_eq_single k]
      · simp [A, B, k]
      · intro l _ hl
        have hn : i ≠ l.val := fun hil => hl (Subtype.ext hil.symm)
        simp [A, hn]
      · simp
    · rw [h i hi j]
      symm
      apply Finset.sum_eq_zero
      intro k _
      have hn : i ≠ k.val := fun hik => hi (hik.symm ▸ k.property)
      simp [A, hn]
  rw [he]
  exact (Matrix.rank_mul_le_left A B).trans
    ((Matrix.rank_le_card_width A).trans (le_of_eq (Fintype.card_coe bad)))

theorem seven_multi_jet_budget {I C R D K : Type*} [Fintype I] [DecidableEq I]
    [Fintype C] [Fintype R] [Fintype D] [Field K]
    (J d T : ℕ) (degree : R → I → ℕ) (hdeg : ∀ r i, degree r i < J)
    (s : Finset (D → ℕ)) (hT : ∀ β ∈ s, (∑ k, β k) ≤ T)
    (f : I → C → R → (D → ℕ) → K)
    (c : ℕ → ℕ) (hc : Monotone c)
    (fiber : ∀ r k, k < J → (Finset.univ.filter (fun i => degree r i = k)).card ≤ c k)
    (hlast : c (J - 1) * J ≤ d * Fintype.card I) :
    (Matrix.of fun (i : I) (j : C) =>
      (∑ r, ∑ β ∈ s, f i j r β) -
      (∑ r, ∑ β ∈ s.filter (fun β => degree r i + (∑ k, β k) < J), f i j r β)).rank * J ≤
        Fintype.card R * (Fintype.card I * d * T) := by
  classical
  let fiberSet := fun r k => Finset.univ.filter (fun i => degree r i = k)
  let layers := fun r => (Finset.Ico (J-T) J).biUnion (fiberSet r)
  let bad := Finset.univ.biUnion layers
  have budget (r : R) : (layers r).card * J ≤ Fintype.card I * d * T := by
    have hcard : (layers r).card ≤ T * c (J-1) := by
      calc
        _ ≤ ∑ k ∈ Finset.Ico (J-T) J, (fiberSet r k).card := Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ Finset.Ico (J-T) J, c (J-1) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' := (Finset.mem_Ico.mp hk).2
          exact (fiber r k hk').trans (hc (by omega))
        _ = (J - (J-T)) * c (J-1) := by simp [Nat.card_Ico]
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    calc
      _ ≤ T * c (J-1) * J := Nat.mul_le_mul_right _ hcard
      _ = T * (c (J-1) * J) := Nat.mul_assoc _ _ _
      _ ≤ T * (d * Fintype.card I) := Nat.mul_le_mul_left T hlast
      _ = _ := by ac_rfl
  have hb : bad.card * J ≤ Fintype.card R * (Fintype.card I * d * T) := by
    calc
      _ ≤ (∑ r, (layers r).card) * J := Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ r, (layers r).card * J := by rw [Finset.sum_mul]
      _ ≤ ∑ _r : R, Fintype.card I * d * T := Finset.sum_le_sum fun r _ => budget r
      _ = _ := by simp
  refine le_trans (Nat.mul_le_mul_right J (seven_rank_bad_rows _ bad ?_)) hb
  intro i hi j
  simp only [Matrix.of_apply]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro r _
  have hlow : degree r i + T < J := by
    by_contra h
    exact hi (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨degree r i, Finset.mem_Ico.mpr ⟨by omega, hdeg r i⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩)
  have heq : s.filter (fun β => degree r i + (∑ k, β k) < J) = s := by
    ext β
    rw [Finset.mem_filter]
    exact ⟨And.left, fun h => ⟨h, by have hβ := hT β h; omega⟩⟩
  rw [heq]
end Q484
