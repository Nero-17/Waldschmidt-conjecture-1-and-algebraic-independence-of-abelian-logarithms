import Q484.MixedFull.ZeroReadout
import Q484.Mixed.LogKernel

namespace Q484.Mixed
open Q484.Geometry

/-- LGK, Theorem 1.1, restricted to algebraic inputs in a characteristic-zero
algebraic extension of the rationals, with the branch killing p. -/
def LGKLogarithms : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (T : Type) [Fintype T] (a : T → Kˣ) (f : Kˣ →* Multiplicative L),
      NormalizedLog p (algebraMap K L) f →
      LinearIndependent ℚ (fun i => (f (a i)).toAdd) →
      AlgebraicIndependent ℚ (fun i => (f (a i)).toAdd)

variable {K L T : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {p : ℕ} [Fact p.Prime] [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    [Fintype T]

theorem independentModP.linear_logs {u : Kˣ} (hu : (u : K) = p)
    {a : T → Kˣ} (ha : independentModP u a)
    {f : Kˣ →* Multiplicative L} (hf : NormalizedLog p (algebraMap K L) f) :
    LinearIndependent ℚ (fun i => (f (a i)).toAdd) := by
  classical
  letI : IsUltrametricDist L := (local_norm p L).1
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let d := ∏ j, (c j).den
  have hd : (d : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun j _ => (c j).den_ne_zero :
      (∏ j, (c j).den) ≠ 0)
  have hex (j : T) : ∃ m : ℤ, (m : ℚ) = (d : ℚ) * c j := by
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem (fun k => (c k).den) (Finset.mem_univ j)
    refine ⟨(r : ℤ) * (c j).num, ?_⟩
    change d = (c j).den * r at hr
    rw [hr]
    push_cast
    rw [mul_comm ((c j).den : ℚ), mul_assoc, mul_comm ((c j).den : ℚ), Rat.mul_den_eq_num]
  choose m hm using hex
  have hsum : (∑ j, (m j : ℚ) • (f (a j)).toAdd) = 0 := by
    simp only [hm, mul_smul, ← Finset.smul_sum, hc, smul_zero]
  have he : f (∏ j, a j ^ m j) = 1 := by
    rw [← Multiplicative.toAdd.injective.eq_iff, map_prod]
    simp only [map_zpow]
    change (∑ j, m j • (f (a j)).toAdd) = 0
    simp only [zsmul_eq_mul]
    simpa only [Algebra.smul_def, map_intCast] using hsum
  obtain ⟨n, hn, k, hk⟩ := (hf.kill_iff u hu _).mp he
  have hz := hm i
  rw [ha m n hn k hk, Pi.zero_apply, Int.cast_zero] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left hd

theorem positive_arity_of_mixed_relation (lgk : LGKLogarithms)
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {n : ℕ} (x : Fin n → L) {u : Kˣ} (hu : (u : K) = p)
    {a : T → Kˣ} (ha : independentModP u a)
    {f : Kˣ →* Multiplicative L} (hf : NormalizedLog p (algebraMap K L) f)
    {r : MvPolynomial (Fin n ⊕ T) ℚ} (hr : r ≠ 0)
    (hz : MvPolynomial.aeval (Sum.elim x (fun i => (f (a i)).toAdd)) r = 0) :
    0 < n := by
  by_contra! h
  obtain rfl := Nat.eq_zero_of_le_zero h
  have hi := lgk K p L dense T a f hf (ha.linear_logs hu hf)
  exact hr (algebraicIndependent_iff.mp ((empty_abelian_readout_iff x _).mpr hi) r hz)

#print axioms positive_arity_of_mixed_relation
end Q484.Mixed
