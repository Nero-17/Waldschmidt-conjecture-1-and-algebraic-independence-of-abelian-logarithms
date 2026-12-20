import Q484.HeightFull.RankStopActualPlace
import Q484.Division.ReceivePadic

namespace Q484.CompareFull.Split
open NumberField IsDedekindDomain Q484.Division Q484.HeightGrid Q484.Crystal
variable {Base F Cp I J : Type} [Field Base] [NumberField Base] [Field F] [NumberField F]
  [Algebra Base F] {p : ℕ} [Fact p.Prime] [NormedField Cp] [CharZero Cp]
  [NormedAlgebra ℚ_[p] Cp] {place : Ideal (𝓞 Base)} [place.IsMaximal]
  [place.LiesOver (Ideal.span {(p : ℤ)})]

open Filter

theorem rankStopSectionWideBound [Finite I] (x : MarkParam I J → ℚ_[p]) :
    ∃ A : ℕ, ∀ i, ‖x (.inr i)‖ ≤ (p:ℝ)^A := by
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h : ∀ᶠ A : ℕ in atTop, ∀ i, ‖x (.inr i)‖ ≤ (p:ℝ)^A :=
    eventually_all.mpr fun i => (tendsto_pow_atTop_atTop_of_one_lt hp).eventually
      (eventually_ge_atTop ‖x (.inr i)‖)
  exact h.exists
#print axioms rankStopSectionWideBound

theorem rankStopSectionInclusionWide
    (ρ : ∀ v : ↥(primesOverFinset place (𝓞 F)), receiveField F p place v →+* Cp)
    (hρ : ∀ v a, ‖ρ v a‖ = ‖a‖) (x : MarkParam I J → ℚ_[p]) (z₀ : I → ℚ)
    (hsmall : ∀ i, ‖(z₀ i : ℚ_[p])‖ ≤ ((p:ℝ)^25)⁻¹) (hn : ∀ i, z₀ i ≠ 0)
    (hx : ∀ j, ‖x (.inl j)‖ ≤ ((p:ℝ)^39)⁻¹) {A : ℕ} (hy : ∀ i, ‖x (.inr i)‖ ≤ (p:ℝ)^A) :
    let σ := fun v => (ρ v).comp (algebraMap F (receiveField F p place v))
    let z := fun v => ρ v ∘ (rankStopActualIncl F p place v ∘ x)
    let small := fun i => algebraMap ℚ F (z₀ i)
    (∀ v i, z v i = algebraMap ℚ_[p] Cp (x i)) ∧
    (∀ v i, σ v (small i) = algebraMap ℚ_[p] Cp (z₀ i : ℚ_[p])) ∧
    (∀ v i, ‖σ v (small i)‖ * (p:ℝ)^6 < 1 ∧ σ v (small i) ≠ 0) ∧
    (∀ v j, ‖z v (.inl j)‖ ≤ ((p:ℝ)^39)⁻¹) ∧
    (∀ v i, ‖σ v (small i)‖ ≤ ((p:ℝ)^25)⁻¹) ∧
    (∀ v i, ‖z v (.inr i)‖ ≤ (p:ℝ)^A) := by
  intro σ z small
  have hz (v) (i) : z v i = algebraMap ℚ_[p] Cp (x i) := by
    have iso : Isometry (ρ v) := by
      apply Isometry.of_dist_eq
      intro a b
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, hρ]
    change ρ v (algebraMap ℚ_[p] (receiveField F p place v) (x i)) = _
    refine DenseRange.induction_on (Padic.denseRange_ratCast p) (x i)
      (isClosed_eq (iso.continuous.comp (continuous_algebraMap ℚ_[p] (receiveField F p place v)))
        (continuous_algebraMap ℚ_[p] Cp)) ?_
    intro a
    simp
  have hs (v) (i) : σ v (small i) = algebraMap ℚ_[p] Cp (z₀ i : ℚ_[p]) := by
    simp [small]
  refine ⟨hz, hs, ?_, ?_, ?_, ?_⟩
  · intro v i
    rw [hs, norm_algebraMap']
    have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hsmall i) (by positivity)) ?_, ?_⟩
    · rw [inv_mul_lt_iff₀ (by positivity : (0:ℝ) < (p:ℝ)^25), mul_one]
      exact pow_lt_pow_right₀ hp (by norm_num)
    · simp [hn i]
  · intro v j
    rw [hz, norm_algebraMap']
    exact hx j
  · intro v i
    rw [hs, norm_algebraMap']
    exact hsmall i
  · intro v i
    rw [hz, norm_algebraMap']
    exact hy i

#print axioms rankStopSectionInclusionWide
end Q484.CompareFull.Split

