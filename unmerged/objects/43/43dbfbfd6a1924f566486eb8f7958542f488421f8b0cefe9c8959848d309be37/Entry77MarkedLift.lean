import Q484.Katz.Entry77PlaceExtend
import Q484.Division.MarkedPlace

namespace Q484.Katz
open Q484.Division NumberField IsDedekindDomain

variable {Base K : Type} [Field Base] [NumberField Base] [NormedField K] [IsUltrametricDist K]
    (F : Type) [Field F] [NumberField F] [Algebra Base F]
    (p : ℕ) [hp : Fact p.Prime]

theorem entry77MarkedBall (σ : Base →+* K) (hπ : ‖(p : K)‖ = (p : ℝ)⁻¹) (x : Base) :
    ‖σ x‖ ≤ 1 ↔
      (⟨markedPlace σ, markedPlace_isPrime σ, markedPlace_ne_bot σ hp.out hπ⟩ :
        HeightOneSpectrum (𝓞 Base)).valuation Base x ≤ 1 := by
  let u : HeightOneSpectrum (𝓞 Base) :=
    ⟨markedPlace σ, markedPlace_isPrime σ, markedPlace_ne_bot σ hp.out hπ⟩
  have reduce : ∀ y, u.valuation Base y ≤ 1 →
      ‖σ y‖ ≤ 1 ∧ (u.valuation Base y < 1 → ‖σ y‖ < 1) := by
    intro y hy
    obtain ⟨a, ha, b, e⟩ := (valuation_le_one_iff_denominator u y).mp hy
    have ea : ‖σ (algebraMap (𝓞 Base) Base a)‖ = 1 :=
      le_antisymm (integral_norm_le_one σ a) (not_lt.mp ha)
    have en := congrArg (fun z => ‖σ z‖) e
    simp only [map_mul, norm_mul, ea, one_mul] at en
    rw [en]
    refine ⟨integral_norm_le_one σ b, fun h => (mem_markedPlace σ b).mp ?_⟩
    change b ∈ u.asIdeal
    rw [← u.intValuation_lt_one_iff_mem, ← u.valuation_of_algebraMap (K := Base)]
    change u.valuation Base (algebraMap (𝓞 Base) Base b) < 1
    rw [← e, map_mul, u.valuation_of_algebraMap, (u.intValuation_eq_one_iff_mem_primeCompl a).mpr ha,
      one_mul]
    exact h
  refine ⟨fun h => ?_, fun hy => (reduce x hy).1⟩
  by_contra! hx
  change 1 < u.valuation Base x at hx
  have hi : u.valuation Base x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx
  have lt := (reduce x⁻¹ hi.le).2 hi
  have xn : x ≠ 0 := by intro he; simp [he] at hx
  rw [map_inv₀, norm_inv, inv_lt_one₀ (norm_pos_iff.mpr ((map_ne_zero σ).mpr xn))] at lt
  exact lt.not_ge h

theorem entry77MarkedLift [IsAlgClosed K] [CompleteSpace K]
    (σ : Base →+* K) (hπ : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    letI := markedPlace_isMaximal σ hp.out hπ
    letI := markedPlace_liesOver σ hp.out hπ
    ∃ lift : ∀ v, receiveField F p (markedPlace σ) v →+* K,
      (∀ v a, ‖lift v a‖ = ‖a‖) ∧
      ∀ v a, lift v (algebraMap F _ (algebraMap Base F a)) = σ a := by
  letI := markedPlace_isMaximal σ hp.out hπ
  letI := markedPlace_liesOver σ hp.out hπ
  exact entry77PlaceExtend F p (markedPlace σ) σ hπ (entry77MarkedBall p σ hπ)

#print axioms entry77MarkedLift
end Q484.Katz
