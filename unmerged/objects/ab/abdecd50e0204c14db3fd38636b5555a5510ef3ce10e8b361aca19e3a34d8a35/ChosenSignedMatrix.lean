import Q484.HeightFull.ChosenSignedCorrected
namespace Q484.JointCrystal
open Q484.Tensor MvPolynomial
variable {F K E V U X : Type} [Field F] [NormedField K] [NormedField E] [Fintype X] [DecidableEq X]

theorem signed_pair_matrix (σ : F →+* K) (τ : K →+* E)
    (hτ : ∀ a, ‖τ a‖ = ‖a‖)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (hu : ∀ a b : E, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (idx : U → V) (x : V → K) (z : V → E) (hx : τ ∘ x = z)
    (raw lift right : Matrix X X F) (target : Matrix X X E)
    (P : Matrix X X (MvPolynomial U F)) (M A Q fee : ℝ)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hraw : ∀ i j, ‖σ (raw i j)‖ ≤ (2:ℝ)^M)
    (hfee : Q + Real.logb 2 (max 1 fee)/40 ≤ A)
    (h : ∀ i j, ‖target i j - eval₂Hom (τ.comp σ) z (rename idx (P i j))‖ ≤ (2:ℝ)^(-40*A)*fee) :
    let φ := τ.comp σ
    let ev := (eval₂Hom φ z).comp (rename idx).toRingHom
    let err := raw.map φ - target + P.map ev * (1-right.map φ)
    (∀ i j, ‖err i j - φ (lift i j)‖ ≤ (2:ℝ)^(-40*Q)) →
    ∀ i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*Q)) (σ (raw i j))
      (eval (x ∘ idx) (MvPolynomial.map σ ((P * right.map (C : F →+* MvPolynomial U F) + lift.map (C : F →+* MvPolynomial U F)) i j))) := by
  intro φ ev err he i j
  refine signed_pair_corrected σ τ hτ ultra hu idx x z hx (raw i j) (lift i j) (target i j)
    (P i j) ((P * right.map (C : F →+* MvPolynomial U F)) i j) M A Q fee hM hQ (hraw i j) hfee (h i j) ?_
  have mapEq : (P * right.map (C : F →+* MvPolynomial U F)).map ev = P.map ev * right.map φ := by
    ext a b : 1
    have hc (v : F) : ev (C v) = φ v := by
      change eval₂Hom φ z (rename idx (C v)) = _
      rw [rename_C,eval₂Hom_C]
    simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,map_mul,hc]
  have eq : ev (P i j - (P * right.map (C : F →+* MvPolynomial U F)) i j) = (P.map ev * (1-right.map φ)) i j := by
    rw [map_sub,Matrix.mul_sub,Matrix.mul_one,← mapEq]
    rfl
  change ‖φ (raw i j) - target i j + ev (P i j - (P * right.map (C : F →+* MvPolynomial U F)) i j) - φ (lift i j)‖ ≤ _
  rw [eq]
  exact he i j

#print axioms signed_pair_matrix
end Q484.JointCrystal
