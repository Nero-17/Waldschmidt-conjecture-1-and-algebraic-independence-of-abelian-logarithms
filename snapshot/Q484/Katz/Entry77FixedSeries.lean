import Q484.Katz.Entry77FixedSeriesFlow

namespace Q484.Katz
open Q484.CrystalFull MvPowerSeries
variable {K σ : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] [Fintype σ]
set_option maxHeartbeats 2400000

theorem entry77FixedSeries (c : Fin 2 → K) (v : Fin 2 → σ → Fin 2 → K) {A : ℝ} (ha : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Fin 2 × Fin 3 → K, (∀ i, ‖z i‖ ≤ A) →
      ∀ i (d : σ →₀ ℕ), ‖coeff d (jetPointFamily z c v i)‖ ≤ (2:ℝ)^(C*((d.degree:ℝ)+1)) := by
  classical
  let f (j : σ) (i : Fin 2 × Fin 3) : MvPolynomial (Fin 2 × Fin 3) K :=
    ![MvPolynomial.X (i.1,1) * MvPolynomial.C (v i.1 j 0),
      (6 * MvPolynomial.X (i.1,0)^2 - MvPolynomial.C (c i.1)) * MvPolynomial.C (v i.1 j 0),
      MvPolynomial.X (i.1,0) * MvPolynomial.C (v i.1 j 0) + MvPolynomial.C (v i.1 j 1)] i.2
  obtain ⟨C,hC,run⟩ := entry77FixedFlow (fun j => polynomialField (f j)) ha
  refine ⟨C,hC,?_⟩
  intro z hz
  apply run (jetPointFamily z c v)
  · rintro j ⟨i,b⟩
    obtain ⟨_,h₀,h₁,h₂⟩ := jetAtPoint_spec (fun k => z (i,k)) (c i) (v i)
    rw [polynomialField_X]
    fin_cases b
    · simpa [f,jetPointFamily, MvPowerSeries.algebraMap_apply] using h₀ j
    · simpa [f,jetPointFamily, MvPowerSeries.algebraMap_apply] using h₁ j
    · simpa [f,jetPointFamily, MvPowerSeries.algebraMap_apply] using h₂ j
  · rintro ⟨i,b⟩
    unfold jetPointFamily
    rw [(jetAtPoint_spec (fun k => z (i,k)) (c i) (v i)).1 b]
    exact hz _

#print axioms entry77FixedSeries
end Q484.Katz
