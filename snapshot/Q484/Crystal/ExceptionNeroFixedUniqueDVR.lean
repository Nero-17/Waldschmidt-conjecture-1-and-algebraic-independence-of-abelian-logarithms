import Q484.Katz.Entry77MarkedLift

namespace Q484.Crystal.NeroFirstCopy
open Q484.Division Q484.Katz NumberField IsDedekindDomain

variable {L K : Type} [Field L] [NumberField L] [NormedField K] [IsUltrametricDist K]
    (F : Type) [Field F] [NumberField F] [Algebra L F]
    (p : ℕ) [hp : Fact p.Prime]

theorem fixedUniqueDVR (σ : L →+* K) (hπ : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    letI := markedPlace_isMaximal σ hp.out hπ
    letI := markedPlace_liesOver σ hp.out hπ
    ∀ (v : ↥(primesOverFinset (markedPlace σ) (𝓞 F))) (x : L),
      ‖algebraMap F (receiveField F p (markedPlace σ) v) (algebraMap L F x)‖ = ‖σ x‖ := by
  letI := markedPlace_isMaximal σ hp.out hπ
  letI := markedPlace_liesOver σ hp.out hπ
  exact entry77BaseNorm F p (markedPlace σ) σ hπ (entry77MarkedBall p σ hπ)

theorem fixedUniqueDVREq {E : Type} [NormedField E] [IsUltrametricDist E]
    (σ : L →+* K) (τ : L →+* E) (hσ : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (hτ : ‖(p : E)‖ = (p : ℝ)⁻¹) (h : markedPlace σ = markedPlace τ) (x : L) :
    ‖σ x‖ = ‖τ x‖ := by
  have he : entry77Abs σ = entry77Abs τ := by
    apply entry77NormEqual _ _ (x := (p : L)⁻¹)
    · change 1 < ‖σ _‖
      rw [map_inv₀, map_natCast, norm_inv, hσ, inv_inv]
      exact_mod_cast hp.out.one_lt
    · change ‖τ _‖ = ‖σ _‖
      rw [map_inv₀, map_inv₀, map_natCast, map_natCast, norm_inv, norm_inv, hσ, hτ]
    · intro y
      change ‖σ y‖ ≤ 1 ↔ ‖τ y‖ ≤ 1
      rw [entry77MarkedBall p σ hσ, entry77MarkedBall p τ hτ]
      have hv :
          (⟨markedPlace σ, markedPlace_isPrime σ, markedPlace_ne_bot σ hp.out hσ⟩ :
            HeightOneSpectrum (𝓞 L)) =
          ⟨markedPlace τ, markedPlace_isPrime τ, markedPlace_ne_bot τ hp.out hτ⟩ := by
        ext1
        exact h
      rw [hv]
  exact DFunLike.congr_fun he x

#print axioms fixedUniqueDVR
#print axioms fixedUniqueDVREq
end Q484.Crystal.NeroFirstCopy
