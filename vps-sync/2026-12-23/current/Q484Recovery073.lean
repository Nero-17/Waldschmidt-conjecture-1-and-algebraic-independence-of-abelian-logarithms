import JActualAppWeightedCost
namespace Q484.Spectral
theorem recovery073 {J : Type} [Fintype J] [Nonempty J] (L : ℕ)
    (B D U : ℝ) (hU : 1 ≤ U)
    (hL0 : (L : ℝ) ≤ (2 : ℝ) ^ (B * U))
    (hJ0 : (Fintype.card J : ℝ) ≤ (2 : ℝ) ^ (D * U)) :
    let A := max 0 (max B D)
    ∃ N : ℕ, N = ⌈A * U⌉₊ ∧ L ≤ 2 ^ N ∧ Fintype.card J ≤ 2 ^ N ∧
      (N : ℝ) ≤ (A + 1) * U ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 2 →
        a * (Real.log (Fintype.card ((Fin (2*L+1) × Bool) × J)) / Real.log 2) ≤
          10*((A+1)*U) := by
  intro A
  have hA : 0 ≤ A := le_max_left _ _
  have hu : 0 ≤ U := by linarith
  have hb : B ≤ A := le_trans (le_max_left B D) (le_max_right _ _)
  have hd : D ≤ A := le_trans (le_max_right B D) (le_max_right _ _)
  have hL : (L : ℝ) ≤ (2 : ℝ) ^ (A * U) :=
    hL0.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hb hu))
  have hJ : (Fintype.card J : ℝ) ≤ (2 : ℝ) ^ (A * U) :=
    hJ0.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hd hu))
  let N := ⌈A * U⌉₊
  have hceil : A * U ≤ (N : ℝ) := Nat.le_ceil _
  have hpow : (2 : ℝ) ^ (A * U) ≤ (2 : ℝ) ^ N := by
    calc
      _ ≤ (2 : ℝ) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
      _ = _ := Real.rpow_natCast _ _
  have hl : L ≤ 2^N := by exact_mod_cast hL.trans hpow
  have hj : Fintype.card J ≤ 2^N := by exact_mod_cast hJ.trans hpow
  have hlt : (N : ℝ) < A * U + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hA (by linarith : 0 ≤ U))
  have hn : (N : ℝ) ≤ (A+1)*U := by linarith
  exact ⟨N,rfl,hl,hj,hn,fun _ ha ha2 =>
    actualWeightedCount29 hl hj ha ha2 (by nlinarith) hn⟩
#print axioms recovery073
end Q484.Spectral
