import Q484.MixedFull.JetPolynomialCost
namespace Q484.HeightFull
open Q484.Mixed Q484.Readout Q484.PositiveSection MvPolynomial
open scoped Classical
variable {ρ F U : Type} [Fintype ρ] [Field F] {d : ℕ}

private theorem sectionWordScale (W W' : Fin d → ρ → MvPolynomial ρ F) (fac : Fin d → F)
    (hW : ∀ i j, W' i j = C (fac i) * W i j)
    {m : ℕ} (a : Fin m → Fin d) (p : MvPolynomial ρ F) (c : F) :
    wordDeriv (fun i q => ∑ j, W' i j * pderiv j q) a (C c * p) =
      C (c * ∏ j, fac (a j)) * wordDeriv (fun i q => ∑ j, W i j * pderiv j q) a p := by
  induction m generalizing p c with
  | zero => simp [wordDeriv]
  | succ m ih =>
    have eq : (∑ j, W' (a 0) j * pderiv j (C c * p)) =
        C (c * fac (a 0)) * ∑ j, W (a 0) j * pderiv j p := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [hW, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero, map_mul]
      ring
    rw [wordDeriv, wordDeriv, eq, ih, Fin.prod_univ_succ, mul_assoc]
    rfl

theorem rankStopSectionJetScale (W W' : Fin d → ρ → MvPolynomial ρ F) (fac : Fin d → F)
    (hW : ∀ i j, W' i j = C (fac i) * W i j)
    (q : U → MvPolynomial ρ F) (u : U) (k : Fin d → ℕ) :
    mixedJetPoly W' q u k = C (∏ i, fac i ^ k i) * mixedJetPoly W q u k := by
  unfold mixedJetPoly zeroWordSum wordCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  split
  · rename_i h
    have he : (∏ i, fac i ^ k i) = ∏ j, fac (a j) := by
      conv_lhs => arg 2; ext i; rw [← congrFun h i]
      simp only [wordIndex, ← Finset.prod_pow_eq_pow_sum]
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro j _
      simp [apply_ite]
    have hw := sectionWordScale W W' fac hW a (q u) 1
    simp only [map_one,one_mul] at hw
    dsimp only
    rw [hw,he,mul_left_comm]
  · rw [mul_zero]
#print axioms rankStopSectionJetScale
end Q484.HeightFull

