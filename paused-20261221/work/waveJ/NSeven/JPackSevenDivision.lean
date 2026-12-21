import Mathlib
namespace Q484.PackSeven

theorem split_division {p : ℕ} [Fact p.Prime] {L : Type*} [NormedField L]
    [NormedAlgebra ℚ_[p] L] {d : ℕ}
    {G : Type*} [AddCommGroup G] (e : (Fin d → L) → G) (r : ℝ) (h0 : e 0 = 0)
    (hadd : ∀ x y : Fin d → L, ‖x‖ ≤ r → ‖y‖ ≤ r → e (x+y) = e x + e y)
    (l : Fin d → L) (hl : ‖l‖ ≤ r) (N j : ℕ) (hN : ¬ p ∣ N)
    (Y : G) (hY : N • Y = j • e l) :
    ‖j • ((N : L)⁻¹ • l)‖ ≤ r ∧ N • (Y - e (j • ((N : L)⁻¹ • l))) = 0 := by
  have hn : ‖(N : L)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] L), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hN)
  have hne : (N : L) ≠ 0 := by
    intro he
    rw [he, norm_zero] at hn
    exact zero_ne_one hn
  let x := (N : L)⁻¹ • l
  have hx : ‖x‖ ≤ r := by
    unfold x
    rwa [norm_smul, norm_inv, hn, inv_one, one_mul]
  have hd : N • x = l := by
    unfold x
    rw [← Nat.cast_smul_eq_nsmul L, smul_smul, mul_inv_cancel₀ hne, one_smul]
  have hp (m : ℕ) : ‖(m : ℚ_[p])‖ ≤ 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ]
      exact (IsUltrametricDist.norm_add_le_max (m : ℚ_[p]) 1).trans
        (max_le ih (by simp))
  have hs (m : ℕ) : ‖m • x‖ ≤ r := by
    have hm : ‖(m : L)‖ ≤ 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] L) m, norm_algebraMap']
      exact hp m
    rw [← Nat.cast_smul_eq_nsmul L m x, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg x) hm).trans hx
  have hmul : ∀ k : ℕ, e (k • x) = k • e x ∧ ‖k • x‖ ≤ r := by
    intro k
    induction k with
    | zero => simp [h0, (norm_nonneg x).trans hx]
    | succ k ih =>
      constructor
      · rw [succ_nsmul, hadd _ _ ih.2 hx, ih.1, succ_nsmul]
      · exact hs (k+1)
  refine ⟨(hmul j).2, ?_⟩
  change N • (Y - e (j • x)) = 0
  have he : e l = N • e x := by rw [← hd]; exact (hmul N).1
  rw [smul_sub, hY, he, (hmul j).1]
  exact sub_eq_zero.mpr (smul_comm j N (e x))

end Q484.PackSeven

