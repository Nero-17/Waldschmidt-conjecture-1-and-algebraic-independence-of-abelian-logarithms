import Q484.MixedSlots.ThreeGridZeroBadLogN7
namespace Q484.Crystal.NeroFirstCopy
open Q484.Local Q484.Smooth MvPolynomial
open scoped NumberField Classical

theorem threeGridZeroBadFixedN7 {K V I Ω S : Type} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] {E : S → Type} [∀ v, NormedField (E v)]
    [∀ v, IsUltrametricDist (E v)] [∀ v, NormedAlgebra ℚ_[p] (E v)]
    {L T : Type} [Field L] [Algebra L K] [NormedField T]
    (τ : L →+* T) (Γ : V → T) (embed : ∀ v, K →+* E v)
    (ρ : ∀ v, T →+* E v) (iso : ∀ v, Isometry (ρ v))
    (compat : ∀ v a, ρ v (τ a) = embed v (algebraMap L K a))
    (perm : S → Equiv.Perm I)
    (raw : Ω → Matrix I I (MvPolynomial V K)) (n N D b : ℕ) (hn : 0 < n) (hN : 0 < N)
    {R H cost : ℝ} {degree : ℕ}
    (hlog : Real.log (n:ℝ) ≤ Real.log (b:ℝ) + cost)
    (hx : ∀ a, ‖Γ a‖ ≤ R)
    (clear : ∀ u i j m, IdealClears (Ideal.span {((n*(12*N^4)^D:ℕ) : 𝓞 K)}) ((raw u i j).coeff m))
    (hd : ∀ u i j, (raw u i j).totalDegree ≤ degree)
    (price : Real.log (b:ℝ) + cost + D * (Real.log 12 + 4 * Real.log (N:ℝ)) +
      degree * Real.log (max 1 R) ≤ H * Real.log 2) :
    (∀ v a, ρ v (τ a) = embed v (algebraMap L K a)) ∧
    Real.log ((n*(12*N^4)^D:ℕ):ℝ) ≤ Real.log (b:ℝ) + cost +
      D * (Real.log 12 + 4 * Real.log (N:ℝ)) ∧
    ∀ v u i j, ‖(((waveShear (perm v) (raw u)).map (MvPolynomial.map (embed v))).map
      (eval (fun a => ρ v (Γ a)))) i j‖ ≤ (2 : ℝ)^H := by
  refine ⟨compat, threeGridZeroBadLogN7 p embed (fun v a => ρ v (Γ a)) perm raw
    n N D b hn hN hlog ?_ clear hd price⟩
  intro v a
  have he := (iso v).dist_eq (Γ a) 0
  rw [map_zero, dist_zero_right, dist_zero_right] at he
  exact he.le.trans (hx a)

#print axioms threeGridZeroBadFixedN7
end Q484.Crystal.NeroFirstCopy
