import Q484.Mixed.MixedConclusion
import Q484.Mixed.MarkedEquation

open Q484.Geometry Q484.Mixed Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.QuantTheta

variable {L : Type} [NontriviallyNormedField L] [CharZero L]

theorem mixedIntNorm (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (a : ℤ) :
    ‖(a : L)‖ = (padicNorm p (a : ℚ) : ℝ) := by
  rw [← map_intCast (algebraMap ℚ_[p] L), norm_algebraMap', ← Rat.cast_intCast]
  exact Padic.eq_padicNorm _

theorem mixedScale {idx : Type} {x : idx → L} (hi : AlgebraicIndependent ℚ x)
    {n : ℤ} (hn : n ≠ 0) : AlgebraicIndependent ℚ (fun i => (n : L) * x i) := by
  refine Q484.Main.unscale _ (n : ℚ)⁻¹ (inv_ne_zero (by exact_mod_cast hn)) ?_
  have hn' : (n : L) ≠ 0 := by exact_mod_cast hn
  simp only [Rat.cast_inv, Rat.cast_intCast, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]
  exact hi

theorem mixedSmallScale {idx : Type} [Fintype idx] {x : idx → L}
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hi : AlgebraicIndependent ℚ x) {d : ℕ} (hd : 0 < d) {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ d ∣ k ∧ AlgebraicIndependent ℚ (fun i => (k : L) * x i) ∧
      ∀ i, ‖(k : L) * x i‖ < ε := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    (local_norm p L).2.2.1).const_mul ‖(d : L)‖).mul_const ‖x‖
  obtain ⟨r,hr⟩ := (h.eventually (gt_mem_nhds (by simpa using he))).exists
  refine ⟨d * p^r, Nat.mul_pos hd (pow_pos hp.out.pos _), dvd_mul_right _ _, ?_, ?_⟩
  · simpa only [Int.cast_natCast] using mixedScale hi
      (show ((d * p^r : ℕ) : ℤ) ≠ 0 by exact_mod_cast (Nat.mul_pos hd (pow_pos hp.out.pos r)).ne')
  · intro i
    rw [norm_mul, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (by positivity)) hr

theorem mixedIndependence (main : allPlacesMixedLogarithm)
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    [Algebra K L] (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {A : AbelianVariety K} {E : VectorExtension A} (hu : E.universal)
    {n : ℕ} {C : E.parameters (Fin n)} (hc : E.goodParameters C)
    {l : E.points →+ (Fin n → L)} (hl : E.normalizedLog p C l)
    {x : E.points} (hd : A.cyclicDense (E.project (fieldSource K) x))
    {T : Type} [Fintype T] {u : Kˣ} (hp : (u : K) = p)
    {a : T → Kˣ} (ha : independentModP u a)
    {f : Kˣ →* Multiplicative L} (hf : NormalizedLog p (algebraMap K L) f) :
    AlgebraicIndependent ℚ (Sum.elim (l x) (fun i => (f (a i)).toAdd)) := by
  obtain ⟨g,hg,h⟩ := (main K p L dense A E hu).2 n C hc
  have eq := (E.exists_unique_normalizedLog (L := L) p C hc).unique hg hl
  subst g
  exact (h x hd T u hp a ha f hf).restrictScalars (algebraMap ℚ K).injective

theorem mixedMarkedIndependence {F I T : Type} [Field F]
    {A : AbelianVariety F} {E : VectorExtension A}
    (l : E.points →+ (I → L)) (g : Fˣ →* Multiplicative L)
    {R : E.points} {a : T → Fˣ}
    (hi : AlgebraicIndependent ℚ (Sum.elim (l R) (fun i => (g (a i)).toAdd)))
    {k : ℕ} (hk : 0 < k) {M : E.points × Additive (T → Fˣ)}
    (hM : M.1 = k • R) (hg : ∀ i, g (M.2.toMul i) = (g (a i)) ^ k) :
    AlgebraicIndependent ℚ (Sum.elim (l M.1) (fun i => (g (M.2.toMul i)).toAdd)) := by
  have h := mixedScale hi (show (k : ℤ) ≠ 0 by exact_mod_cast hk.ne')
  have heq : (fun i => ((k : ℤ) : L) * Sum.elim (l R) (fun i => (g (a i)).toAdd) i) =
      Sum.elim (l M.1) (fun i => (g (M.2.toMul i)).toAdd) := by
    funext i
    rcases i with i | i
    · simp [hM, nsmul_eq_mul]
    · rw [Sum.elim_inr, Sum.elim_inr, hg i, Int.cast_natCast]
      exact (nsmul_eq_mul k (g (a i)).toAdd).symm
  rwa [heq] at h

end Q484.QuantTheta
