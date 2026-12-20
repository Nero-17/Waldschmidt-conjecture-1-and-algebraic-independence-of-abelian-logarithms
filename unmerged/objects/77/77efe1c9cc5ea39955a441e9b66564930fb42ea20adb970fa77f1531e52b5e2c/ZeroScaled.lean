import Q484.MixedFull.ZeroToric

namespace Q484.Mixed

set_option maxHeartbeats 1500000 in
theorem positive_arity_of_scaled_relation
    {K L T : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {p : ℕ} [Fact p.Prime] [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    [Fintype T] (lgk : LGKLogarithms)
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {n : ℕ} (x : Fin n → L) {u : Kˣ} (hu : (u : K) = p)
    {a : T → Kˣ} (ha : independentModP u a)
    {f : Kˣ →* Multiplicative L} (hf : NormalizedLog p (algebraMap K L) f)
    {e k : ℕ} (he : 0 < e) (hk : 0 < k) {v : T → ℤ} {b : T → Kˣ}
    (hb : b = fun i => (a i ^ e / u ^ v i) ^ k)
    {r : MvPolynomial (Fin n ⊕ T) ℚ} (hr : r ≠ 0)
    (hz : MvPolynomial.aeval (Sum.elim x (fun i => (f (b i)).toAdd)) r = 0) :
    0 < n := by
  letI : IsUltrametricDist L := (Q484.Geometry.local_norm p L).1
  have hpow (i : T) : (f (b i)).toAdd = (e * k) • (f (a i)).toAdd := by
    rw [hb]
    simp only [map_pow, map_div, map_zpow, hf.kill u hu, one_zpow, div_one, ← pow_mul]
    <;> rfl
  have hi : LinearIndependent ℚ (fun i => (f (b i)).toAdd) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hzero : (∑ j, c j • (f (a j)).toAdd) = 0 := by
      have hmul : ((e * k : ℕ) : L) * (∑ j, c j • (f (a j)).toAdd) = 0 := by
        rw [← nsmul_eq_mul, Finset.smul_sum]
        have hcomm (q : ℚ) (z : L) : (e * k) • (q • z) = q • ((e * k) • z) := smul_comm _ _ _
        simpa only [hpow, hcomm] using hc
      exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr (Nat.mul_pos he hk).ne')
    exact Fintype.linearIndependent_iff.mp (ha.linear_logs hu hf) c hzero i
  by_contra! h
  obtain rfl := Nat.eq_zero_of_le_zero h
  have hfree := lgk K p L dense T b f hf hi
  exact hr (algebraicIndependent_iff.mp ((empty_abelian_readout_iff x _).mpr hfree) r hz)

#print axioms positive_arity_of_scaled_relation
end Q484.Mixed



