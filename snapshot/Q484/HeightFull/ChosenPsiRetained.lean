import Q484.HeightComplex.RetainedChart
import Q484.HeightFull.ChosenPsiJet
namespace Q484.HeightGrid
open Q484.FourierCut Q484.ChartPhysical Q484.Mixed MvPolynomial
open scoped Classical
set_option maxHeartbeats 1800000
theorem chosenPsiRetained {F I J A T : Type} [Field F] [Fintype A]
    {d D ℓ H bits order : ℕ} (τ : F →+* ℂ) (x : MarkParam I J → F)
    (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial A F)
    (index : ∀ h, T → Fin h → MarkParam I J) (c : I → F) (cut : ℕ)
    (b : (Fin d → ℂ) → A → ℂ) (v : Fin d → Fin d → ℂ)
    {Ω : Set (Fin d → ℝ)} {η ρ δ B C mass : ℝ}
    (hB : 1 ≤ B) (hz : generatorBalls b Ω η ρ B)
    (hm : (((D:ℝ)+1)^Fintype.card A * mass) * B^D ≤ (2:ℝ)^H)
    (hη : 0 < η) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hu : ∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ)
    (hl : 0 < ℓ) (hc : 1 ≤ C) (hcut : 8 * ((bits : ℝ) / ρ + 2 * bits / η) ≤ ℓ)
    (cost : (2 : ℝ) ^ H * (C * (2 * ℓ)) ^ order * (4 * (ℓ : ℝ) + 1) ^ d ≤ 2 ^ bits)
    (hd : order + d < bits) (hC : 2 * Real.pi ≤ C)
    (hdir : ∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ C) (hmass : 0 ≤ mass) :
    let p := MvPolynomial.map (eval x) (chosenPsiCut terms q index c cut)
    p.totalDegree ≤ D → (∀ j, ‖τ (p.coeff j)‖ ≤ mass) →
    retainedJets Ω η ℓ H bits order v (conjugatePolynomial τ p b) := by
  intro p hD ha
  have hs : (p.support.card : ℝ) ≤ ((D:ℝ)+1)^Fintype.card A := by
    exact_mod_cast Q484.Quant.supportCardBound p hD
  refine polynomial_truncation τ p b hD hB hz ?_ hη hρ hδ hu hl hc hcut cost le_rfl hd v hC hdir
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans hB) D)) hm
  refine (Finset.sum_le_sum (fun j _ => ha j)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs hmass
#print axioms chosenPsiRetained
end Q484.HeightGrid

