import Q484.HeightFull.OrbitShiftPureLambda
namespace Q484.Height
open Q484.Crystal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
theorem orbitShiftPureBudget {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
    {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
    (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
    (β : killedBy N U ≃+ ZMod N × ZMod N)
    (p : E →+ (I → B)) (t : U →+ B)
    {K : Type} [NormedField K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [WeierstrassCurve.IsElliptic W] (emb : B →+ W.Point)
    {M : I → Type} [∀ i, Fintype (M i)] (D : ∀ i, M i → B)
    (z : Fin d → ZMod N)
    (hz : z ∉ orbitShiftLocalBad e Q basis β p t W emb (MarkedProjection.orbitDeleted D))
    {S : Type} [Fintype S] (u : S → Kˣ) (loss : S → ℝ) (m : S → ℕ)
    (hu : ∀ i, Real.log (max 1 (max ‖(u i : K)‖ ‖(↑(u i)⁻¹ : K)‖)) ≤
      loss i + m i * MarkedUnit.rowLambda (fun j : Bool × Fin 2 =>
        affineCoords W (emb (orbitShiftActual e Q basis β p t z (.inr j))) false))
    (a : S → ℕ) (sign : S → Bool) :
    ‖∏ i, (if sign i then (u i : K) else (↑(u i)⁻¹ : K)) ^ a i‖ ≤
      (2 : ℝ) ^ ((∑ i, (a i : ℝ) * (loss i + m i * (4 * Real.log ‖(N : K)‖⁻¹))) /
        Real.log 2) := by
  have h := orbitShiftPureTotal e Q basis β p t W emb D z hz
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_div_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))),
    Real.exp_sum, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
  intro i _
  rw [norm_pow, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have he := (hu i).trans (add_le_add_right (mul_le_mul_of_nonneg_left h
    (Nat.cast_nonneg (m i))) (loss i))
  have hb := (Real.log_le_iff_le_exp (by positivity)).mp he
  split
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans hb)
#print axioms orbitShiftPureBudget
end
end Q484.Height
