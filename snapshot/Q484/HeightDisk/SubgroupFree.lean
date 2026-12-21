import Mathlib

namespace Q484.HeightDisk
variable {K G : Type} [NormedField K] [IsUltrametricDist K] [AddCommGroup G]
set_option maxHeartbeats 850000

/-- The additive linear term and the mixed higher terms of the integral
formal group law suffice on the whole open residue disk. -/
theorem formalSubgroup_free (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (H : AddSubgroup G) (t : G → K) (h0 : t 0 = 0)
    (hd : ∀ s ∈ H, ‖t s‖ < 1) (hz : ∀ s ∈ H, t s = 0 → s = 0)
    (hadd : ∀ s ∈ H, ∀ d ∈ H, ‖t (s+d) - (t s + t d)‖ ≤ ‖t s‖ * ‖t d‖)
    {N : ℕ} (hN : ¬ p ∣ N) :
    ∀ s ∈ H, N • s = 0 → s = 0 := by
  intro s hs hns
  have hu := hd s hs
  have hb (n : ℕ) : ‖t (n • s)‖ ≤ ‖t s‖ ∧
      ‖t (n • s) - (n:K)*t s‖ ≤ ‖t s‖ * ‖t s‖ := by
    induction n with
    | zero => simp [h0,mul_self_nonneg]
    | succ n ih =>
      have he := (hadd _ (H.nsmul_mem hs n) s hs).trans
        (mul_le_mul_of_nonneg_right ih.1 (norm_nonneg _))
      rw [succ_nsmul,Nat.cast_succ]
      constructor
      · have hsum := (IsUltrametricDist.norm_add_le_max (t (n • s)) (t s)).trans
          (max_le ih.1 le_rfl)
        have h := (IsUltrametricDist.norm_add_le_max
          (t (n • s+s) - (t (n • s) + t s)) (t (n • s) + t s)).trans
          (max_le (he.trans (mul_le_of_le_one_right (norm_nonneg _) hu.le)) hsum)
        rwa [sub_add_cancel] at h
      · rw [show t (n • s+s) - ((n:K)+1)*t s =
            (t (n • s+s) - (t (n • s) + t s)) + (t (n • s) - (n:K)*t s) by ring]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le he ih.2)
  have hn : ‖(N:K)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) N, norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hN)
  have h := (hb N).2
  rw [hns,h0,zero_sub,norm_neg,norm_mul,hn,one_mul] at h
  apply hz s hs
  by_contra hne
  exact (not_lt_of_ge h) (mul_lt_of_lt_one_right (norm_pos_iff.mpr hne) hu)

#print axioms formalSubgroup_free
end Q484.HeightDisk
