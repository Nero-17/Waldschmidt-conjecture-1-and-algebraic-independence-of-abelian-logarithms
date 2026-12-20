import Q484.SignedFull.DirectFinalJetCost
import Q484.HeightComplex.GridNodeMass
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.Smooth Matrix MvPolynomial
set_option maxHeartbeats 2400000
variable {I J S F : Type} [Field F] [CharZero F] [DecidableEq (Col I J)]
    (σ : F →ₐ[ℚ] ℂ) (curve : I → S) (u : S) (n : ℕ) (row col : J → I)
    (χ q : I → MvPolynomial (FinalParam I J S) F)

theorem finalJetMatrix_mass {H : ℝ} (hH : 0 ≤ H)
    (hχ : ∀ i, nodeMass σ 1 (χ i) ≤ H) (hq : ∀ i, nodeMass σ 1 (q i) ≤ H)
    (i j : Col I J) :
    nodeMass σ 1 (finalJetMatrix F curve u n row col χ q i j) ≤ 2*(1+(n:ℝ)+H) := by
  let μ := fun p : MvPolynomial (FinalParam I J S) F => nodeMass σ 1 p
  have mul {p q : MvPolynomial (FinalParam I J S) F} {a b : ℝ}
      (hp : μ p ≤ a) (hq : μ q ≤ b) : μ (p*q) ≤ a*b :=
    (gridNodeMul σ _ _).trans (mul_le_mul hp hq (nodeMass_pos₀ _ _ _) ((nodeMass_pos₀ _ _ _).trans hp))
  have sub {p q : MvPolynomial (FinalParam I J S) F} {a b : ℝ}
      (hp : μ p ≤ a) (hq : μ q ≤ b) : μ (p-q) ≤ a+b := by
    simp only [μ, gridNodeSimplex, map_sub] at *
    exact (simplexMass_sub _ _).trans (add_le_add hp hq)
  have add {p q : MvPolynomial (FinalParam I J S) F} {a b : ℝ}
      (hp : μ p ≤ a) (hq : μ q ≤ b) : μ (p+q) ≤ a+b := by
    simp only [μ, gridNodeSimplex, map_add] at *
    exact (simplexMass_add _ _).trans (add_le_add hp hq)
  have hx (a : Col I J) : μ ((Pi.single j 1 : Col I J → MvPolynomial (FinalParam I J S) F) a) ≤ 1 := by
    by_cases he : a = j
    · simpa [μ,gridNodeSimplex,he] using (simplexMass_one (ι := FinalParam I J S))
    · simp [μ, nodeMass, Pi.single_apply,he]
  have hv (v : FinalParam I J S) : μ (X v) ≤ 1 := by
    rw [show μ (X v) = _ from gridNodeSimplex σ _,map_X]
    exact simplexMass_X _
  have hn : μ (n : MvPolynomial (FinalParam I J S) F) ≤ (n:ℝ) := by
    rw [← map_natCast (C : F →+* MvPolynomial (FinalParam I J S) F)]
    exact (gridNodeConst σ _).trans (by simp)
  have hsum (p : Fin 2 → MvPolynomial (FinalParam I J S) F) {a : ℝ}
      (hp : ∀ t, μ (p t) ≤ a) : μ (∑ t, p t) ≤ 2*a := by
    rw [Fin.sum_univ_two,two_mul]
    exact add (hp _) (hp _)
  simp only [finalJetMatrix, Matrix.of_apply]
  cases i with
  | scalar => exact (hx .scalar).trans (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  | fixed a b => exact (hx (.fixed a b)).trans (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  | moving a b =>
    simp only [transportedJet, Matrix.mulVec, dotProduct, Matrix.of_apply]
    refine (hsum _ (a := 1*1) (fun t => mul (hv _) (hx _))).trans ?_
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  | log i a =>
    simp only [transportedJet, Matrix.mulVec, dotProduct, Matrix.of_apply]
    refine (hsum _ (a := 1*(1+(n:ℝ)*1*1)) (fun t => mul (hv _) (sub (hx _) (mul (mul hn (hx _)) (hv _))))).trans ?_
    linarith
  | center t =>
    rw [transportedJet]
    refine (sub (add (sub (hx _) (mul (hχ _) (hx _))) (mul (hq _) (hx _))) (mul (mul hn (hx _)) (hv _))).trans ?_
    linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem finalJetMatrix_radius {H : ℝ} (hH : 0 ≤ H)
    (hχ : ∀ i, nodeMass σ 1 (χ i) ≤ H) (hq : ∀ i, nodeMass σ 1 (q i) ≤ H)
    (hdχ : ∀ i, (χ i).totalDegree ≤ 1) (hdq : ∀ i, (q i).totalDegree ≤ 1)
    (L : ℕ) (hL : 1 ≤ L) (i j : Col I J) :
    nodeMass σ L (finalJetMatrix F curve u n row col χ q i j) ≤ 2*(1+(n:ℝ)+H)*(L:ℝ)^2 :=
  (nodeMass_scale σ L hL _ (finalJetMatrix_degree curve u n row col χ q hdχ hdq i j)).trans
    (mul_le_mul_of_nonneg_right (finalJetMatrix_mass σ curve u n row col χ q hH hχ hq i j) (by positivity))

#print axioms finalJetMatrix_radius
end Q484.Signed.Direct
