import JPTowerLength

namespace Q484.HeightGrid

def towerBlockLength (N size : ℕ) (j : Fin (N / size)) : ℕ :=
  size + if j.val + 1 = N / size then N % size else 0

theorem towerBlockLength_sum {N size : ℕ} (hs : 0 < size) (hn : size ≤ N) :
    ∑ j : Fin (N / size), towerBlockLength N size j = N := by
  have hq := Nat.div_pos hn hs
  let last : Fin (N / size) := ⟨N / size - 1, by omega⟩
  have he (j : Fin (N / size)) : j.val + 1 = N / size ↔ j = last := by
    rw [Fin.ext_iff]
    change j.val + 1 = N / size ↔ j.val = N / size - 1
    omega
  simp only [towerBlockLength, he, Finset.sum_add_distrib]
  simpa [Nat.mul_comm] using Nat.div_add_mod N size

def towerBlockIndex (N size : ℕ) :
    (Σ j : Fin (N / size), Fin (towerBlockLength N size j)) → Fin N :=
  fun x => ⟨x.1.val * size + x.2.val, by
    have h := x.2.isLt
    unfold towerBlockLength at h
    have hu := Nat.mul_le_mul_right size (show x.1.val + 1 ≤ N / size from x.1.isLt)
    rw [Nat.add_mul, one_mul] at hu
    have hd := Nat.div_add_mod N size
    rw [Nat.mul_comm size (N / size)] at hd
    split at h <;> omega⟩

theorem towerBlockIndex_injective (N size : ℕ) :
    Function.Injective (towerBlockIndex N size) := by
  have sep (i j : Fin (N / size)) (hi : i < j)
      (a : Fin (towerBlockLength N size i)) :
      i.val * size + a.val < j.val * size := by
    have hn : i.val + 1 ≠ N / size := by omega
    have ha := a.isLt
    rw [towerBlockLength, if_neg hn, Nat.add_zero] at ha
    have h := Nat.mul_le_mul_right size (show i.val + 1 ≤ j.val from hi)
    rw [Nat.add_mul, one_mul] at h
    omega
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have he : i.val * size + a.val = j.val * size + b.val := congrArg Fin.val h
  rcases lt_trichotomy i j with hij | hij | hij
  · have := sep i j hij a
    omega
  · subst j
    have hab : a = b := Fin.ext (Nat.add_left_cancel he)
    subst b
    rfl
  · have := sep j i hij b
    omega

noncomputable def towerBlockEquiv {N size : ℕ} (hs : 0 < size) (hn : size ≤ N) :
    Fin N ≃ (Σ j : Fin (N / size), Fin (towerBlockLength N size j)) :=
  (Equiv.ofBijective (towerBlockIndex N size)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨towerBlockIndex_injective N size, by
        simp only [Fintype.card_sigma, Fintype.card_fin]
        exact towerBlockLength_sum hs hn⟩)).symm

noncomputable def towerGridEquiv (D : Type) {N size : ℕ} (hs : 0 < size) (hn : size ≤ N) :
    Fin N × D ≃ (Σ j : Fin (N / size), Fin (towerBlockLength N size j) × D) where
  toFun x := ⟨(towerBlockEquiv hs hn x.1).1, (towerBlockEquiv hs hn x.1).2, x.2⟩
  invFun x := ((towerBlockEquiv hs hn).symm ⟨x.1,x.2.1⟩, x.2.2)
  left_inv := by
    rintro ⟨i,d⟩
    simp
  right_inv := by
    rintro ⟨i,a,d⟩
    simp

theorem towerGridLengthBudget (r : ℝ) (hr : 8 ≤ r) (N : ℕ)
    (enough : ⌈r^60⌉₊ ≤ N) (j : Fin (N / ⌈r^60⌉₊)) :
    r^31 ≤ 2 * (towerBlockLength N ⌈r^60⌉₊ j : ℝ) ∧
      towerBlockLength N ⌈r^60⌉₊ j ≤ 2 * ⌈r^60⌉₊ := by
  have hp : 0 < r := by linarith
  have hs : 0 < ⌈r^60⌉₊ := Nat.ceil_pos.mpr (pow_pos hp 60)
  have hm := Nat.mod_lt N hs
  have hb : ⌈r^60⌉₊ ≤ towerBlockLength N ⌈r^60⌉₊ j ∧
      towerBlockLength N ⌈r^60⌉₊ j ≤ 2 * ⌈r^60⌉₊ := by
    unfold towerBlockLength
    split <;> omega
  refine ⟨?_, hb.2⟩
  have h : r^31 ≤ r^60 := pow_le_pow_right₀ (by linarith : 1 ≤ r) (by decide)
  have hc : (⌈r^60⌉₊ : ℝ) ≤ (towerBlockLength N ⌈r^60⌉₊ j : ℝ) :=
    Nat.cast_le.mpr hb.1
  linarith [Nat.le_ceil (r^60), Nat.cast_nonneg (α := ℝ) (towerBlockLength N ⌈r^60⌉₊ j)]

end Q484.HeightGrid
