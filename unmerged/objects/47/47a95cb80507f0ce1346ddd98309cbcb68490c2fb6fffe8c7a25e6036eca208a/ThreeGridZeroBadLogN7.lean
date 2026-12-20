import Q484.MixedSlots.ThreeGridZeroBadScaleN7
namespace Q484.Crystal.NeroFirstCopy
open Q484.Local Q484.Smooth MvPolynomial
open scoped NumberField Classical

theorem threeGridZeroBadLogN7 {K V I Ω S : Type} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] {E : S → Type} [∀ v, NormedField (E v)]
    [∀ v, IsUltrametricDist (E v)] [∀ v, NormedAlgebra ℚ_[p] (E v)]
    (embed : ∀ v, K →+* E v) (point : ∀ v, V → E v) (perm : S → Equiv.Perm I)
    (raw : Ω → Matrix I I (MvPolynomial V K)) (n N D b : ℕ) (hn : 0 < n) (hN : 0 < N)
    {R H cost : ℝ} {degree : ℕ}
    (hlog : Real.log (n:ℝ) ≤ Real.log (b:ℝ) + cost)
    (hx : ∀ v a, ‖point v a‖ ≤ R)
    (clear : ∀ u i j m, IdealClears (Ideal.span {((n*(12*N^4)^D:ℕ) : 𝓞 K)}) ((raw u i j).coeff m))
    (hd : ∀ u i j, (raw u i j).totalDegree ≤ degree)
    (price : Real.log (b:ℝ) + cost + D * (Real.log 12 + 4 * Real.log (N:ℝ)) +
      degree * Real.log (max 1 R) ≤ H * Real.log 2) :
    Real.log ((n*(12*N^4)^D:ℕ):ℝ) ≤ Real.log (b:ℝ) + cost +
      D * (Real.log 12 + 4 * Real.log (N:ℝ)) ∧
    ∀ v u i j, ‖(((waveShear (perm v) (raw u)).map (MvPolynomial.map (embed v))).map
      (eval (point v))) i j‖ ≤ (2 : ℝ)^H := by
  have hden : Real.log ((n*(12*N^4)^D:ℕ):ℝ) ≤ Real.log (b:ℝ) + cost +
      D * (Real.log 12 + 4 * Real.log (N:ℝ)) := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    exact add_le_add hlog le_rfl
  exact ⟨hden,threeGridZeroBadScaleClearN7 p embed point perm raw n N D hn hN hx clear hd
    ((add_le_add hden le_rfl).trans price)⟩

#print axioms threeGridZeroBadLogN7
end Q484.Crystal.NeroFirstCopy

