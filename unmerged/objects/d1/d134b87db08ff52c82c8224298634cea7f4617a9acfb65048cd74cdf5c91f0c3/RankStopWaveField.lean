import Q484.HeightFull.MarkedOrbitOutcome
namespace Q484.Height
open Filter
variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    [Algebra L ℂ] [Algebra K ℂ] [IsScalarTower K L ℂ]

noncomputable def rankStopWaveTau (F : IntermediateField K L) : F →ₐ[ℚ] ℂ :=
  ((IsScalarTower.toAlgHom K L ℂ).comp F.val).restrictScalars ℚ

theorem rankStopWaveTau_base (F : IntermediateField K L) (a : K) :
    rankStopWaveTau F (algebraMap K F a) = algebraMap K ℂ a :=
  ((IsScalarTower.toAlgHom K L ℂ).comp F.val).commutes a

theorem rankStopWaveField (fields : ℕ → IntermediateField K L)
    [∀ t, NumberField (fields t)] (seq : ℕ → ℕ) (eF : ℕ)
    (size : ∀ᶠ t in atTop, (Module.finrank ℚ (fields t) : ℝ) +
      Q484.Division.rootDiscr (fields t) ≤ (seq t : ℝ)^eF) :
    ∀ᶠ t in atTop, (Module.finrank ℚ (fields t) : ℝ) +
      Q484.Division.rootDiscr (fields t) ≤ 1*(seq t : ℝ)^eF ∧
      ∀ a : K, rankStopWaveTau (fields t) (algebraMap K (fields t) a) = algebraMap K ℂ a := by
  filter_upwards [size] with t ht
  exact ⟨by simpa only [one_mul] using ht, rankStopWaveTau_base _⟩

theorem rankStopWaveI (i : K) (hi : i^2 = -1) :
    ∃ ii : K, algebraMap K ℂ ii = Complex.I := by
  have h : (algebraMap K ℂ i)^2 = Complex.I^2 := by
    rw [← map_pow, hi, map_neg, map_one, Complex.I_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨i,h⟩
  · exact ⟨-i, by rw [map_neg,h,neg_neg]⟩
#print axioms rankStopWaveI
#print axioms rankStopWaveField
end Q484.Height
