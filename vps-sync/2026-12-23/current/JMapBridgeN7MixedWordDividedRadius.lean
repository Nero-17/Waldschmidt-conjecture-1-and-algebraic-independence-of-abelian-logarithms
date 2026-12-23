import Q484.Local.TowerDerivative
import Q484.Mixed.ExpRadius

namespace Q484.Projection
open Q484.Readout
set_option maxHeartbeats 1800000

/- N7Derivative, lines 884–918, at the factorial division and disk
   restriction in the translation coefficient estimate. Instantiate R
   with the original affine sections, X and gen with the chart generators
   and their surjectivity, D with the translation derivations, and L,p,ρ
   with the receiving field and its admissible radius. Discharge B,hB
   and the bound he on each ev from N7Error. At the call, identify the
   actual coefficient at that same point with the divided word for the
   chosen m,t,w,j. This identification remains to be checked in the
   geometric expansion before replacing these parameters in N7Derivative. -/
theorem n7MixedWordDividedRadius {K R L J : Type} [Field K] [CommRing R] [Algebra K R]
    [NormedField L] [CharZero L] [Algebra K L] [IsUltrametricDist L] [Fintype J]
    (X : J → R) (gen : Function.Surjective (MvPolynomial.aeval (R := K) X))
    {d : ℕ} (D : Fin d → Derivation K R R) (B : ℝ) (hB : 0 < B)
    (p : ℕ) (hp : p.Prime) (hsmall : ‖(p : L)‖ < 1)
    (ρ : ℝ) (hr : 0 < ρ) (hr1 : ρ ≤ 1) (hrp : ρ ^ (p - 1) ≤ ‖(p : L)‖) :
    ∃ M₁ : ℝ, 1 ≤ M₁ ∧
      ∀ ev : R →ₐ[K] L, (∀ j, ‖ev (X j)‖ ≤ B) →
      ∀ (m : Fin d → ℕ) (t : ℕ), t = ∑ i, m i →
      ∀ (w : Fin t → Fin d) (j : J),
        ‖ev (wordDeriv (fun i => D i) w (X j)) / (∏ i, ((m i).factorial : L))‖ *
          (ρ / (2 * M₁)) ^ t ≤ B * (1 / 2 : ℝ) ^ t := by
  letI : NontriviallyNormedField L := NontriviallyNormedField.ofNormNeOne
    ⟨(p : L), Nat.cast_ne_zero.mpr hp.ne_zero, hsmall.ne⟩
  obtain ⟨M,hM,bound⟩ := Q484.Local.generatedWordBound (L := L) X B hB gen D
  refine ⟨M,hM,?_⟩
  intro ev he m t ht w j
  have pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have fac : ρ ^ t ≤ ‖∏ i, ((m i).factorial : L)‖ := by
    rw [ht, norm_prod, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg hr.le (m i))
      (fun i _ => Q484.Mixed.factorial_norm_ge_pow hp hsmall hr.le hr1 hrp (m i))
  have powpos := pow_pos hr t
  rw [norm_div]
  calc
    _ ≤ (B * M ^ t / ρ ^ t) * (ρ / (2 * M)) ^ t := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (div_le_div_of_nonneg_right (bound ev he t w j) (powpos.le.trans fac)).trans
        (div_le_div_of_nonneg_left (by positivity) powpos fac)
    _ = B * (1 / 2 : ℝ) ^ t := by
      rw [div_pow, mul_pow, div_pow, one_pow]
      field_simp <;> ring

#print axioms n7MixedWordDividedRadius
end Q484.Projection
