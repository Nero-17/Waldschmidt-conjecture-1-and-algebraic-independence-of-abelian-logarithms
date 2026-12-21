import JStage1625Deleted
namespace Q484.Tensor
open Module

theorem lastProperLayersCard {D : Type*} (bad : Finset D) (deg : D → ℕ)
    {J t C : ℕ} (h : ∀ d ∈ bad, J - t ≤ deg d ∧ deg d < J)
    (hcount : ∀ j < J, (bad.filter fun d => deg d = j).card ≤ C) :
    bad.card ≤ t * C := by
  classical
  have hcover : bad ⊆ (Finset.Ico (J - t) J).biUnion
      (fun j => bad.filter fun d => deg d = j) := by
    intro d hd
    exact Finset.mem_biUnion.mpr ⟨deg d, Finset.mem_Ico.mpr (h d hd),
      Finset.mem_filter.mpr ⟨hd, rfl⟩⟩
  calc
    bad.card ≤ ((Finset.Ico (J - t) J).biUnion
        (fun j => bad.filter fun d => deg d = j)).card := Finset.card_le_card hcover
    _ ≤ ∑ j ∈ Finset.Ico (J - t) J,
        (bad.filter fun d => deg d = j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.Ico (J - t) J, C :=
      Finset.sum_le_sum (fun j hj => hcount j (Finset.mem_Ico.mp hj).2)
    _ = (J - (J - t)) * C := by simp [Nat.card_Ico]
    _ ≤ t * C := Nat.mul_le_mul_right _ (by omega)

theorem properOuterLayerRatio (J p : ℕ) :
    J * (J + p).choose p = (p+1) * (J+p).choose (p+1) := by
  cases J with
  | zero => simp
  | succ j =>
    have h₁ := Nat.choose_mul_factorial_mul_factorial (show p ≤ j+1+p by omega)
    have h₂ := Nat.choose_mul_factorial_mul_factorial (show p+1 ≤ j+1+p by omega)
    rw [show j+1+p-p = j+1 by omega, Nat.factorial_succ j] at h₁
    rw [show j+1+p-(p+1) = j by omega, Nat.factorial_succ p] at h₂
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos p) (Nat.factorial_pos j))
    calc
      _ = (j+1+p).choose p * p.factorial * ((j+1) * j.factorial) := by ring
      _ = (j+1+p).choose (p+1) * ((p+1) * p.factorial) * j.factorial := h₁.trans h₂.symm
      _ = (p+1) * (j+1+p).choose (p+1) * (p.factorial * j.factorial) := by ring

variable {K E D ι κ : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

theorem stationProperLayerBudget
    (tensor : E →ₗ[K] (D → K)) (rowsA : ι → D) (rowsB : κ → D) (bad : Finset D)
    (hcover : ∀ d, d ∉ Set.range rowsA → d ∉ Set.range rowsB → d ∈ bad)
    (deg : D → ℕ) (J L k m p R : ℕ)
    (hlayers : ∀ d ∈ bad, J - L^k*m ≤ deg d ∧ deg d < J)
    (hcount : ∀ j < J, (bad.filter fun d => deg d = j).card ≤ (j+p).choose p)
    (hbudget : R^18 * ((p+1) * (L^k*m)) ≤ J)
    (s : Set E) (ha : ∀ x ∈ s, ∀ i, tensor x (rowsA i) = 0)
    (hb : ∀ x ∈ s, ∀ j, tensor x (rowsB j) = 0) :
    R^18 * (finrank K (LinearMap.range tensor) + finrank K (Submodule.span K s)) ≤
      R^18 * finrank K E + (J+p).choose (p+1) := by
  have hcard := lastProperLayersCard bad deg hlayers
    (C := (J+p).choose p) (fun j hj => (hcount j hj).trans
      (Nat.choose_le_choose p (by omega)))
  have hdel : R^18 * bad.card ≤ (J+p).choose (p+1) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos p)
    calc
      _ ≤ (p+1) * (R^18 * (L^k*m * (J+p).choose p)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard)
      _ = R^18 * ((p+1) * (L^k*m)) * (J+p).choose p := by ring
      _ ≤ J * (J+p).choose p := Nat.mul_le_mul_right _ hbudget
      _ = _ := properOuterLayerRatio J p
  have h := Nat.mul_le_mul_left (R^18)
    (stationRowsMask_deleted_rank_loss tensor rowsA rowsB bad hcover s ha hb)
  rw [Nat.mul_add (R^18) (finrank K E)] at h
  exact h.trans (Nat.add_le_add_left hdel _)
end Q484.Tensor
