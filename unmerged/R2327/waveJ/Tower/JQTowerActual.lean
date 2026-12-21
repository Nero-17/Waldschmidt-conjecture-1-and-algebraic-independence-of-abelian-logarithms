import Q484.SignedFull.SingleTowerApprox44

namespace Q484.HeightGrid
open MvPolynomial

theorem towerReceiveEvaluationTransport {F K L S : Type} [Field F]
    [NormedField K] [NormedField L] (σ : F →+* K) (τ : K →+* L)
    (x : S → K) (f : MvPolynomial S F) :
    eval (fun i => τ (x i)) (MvPolynomial.map (τ.comp σ) f) =
      τ (eval x (MvPolynomial.map σ f)) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => simp only [map_mul, MvPolynomial.map_X, eval_X, hf]

theorem towerReceiveGeneratorNorm {F K L S V : Type} [Field F]
    [NormedField K] [NormedField L] (σ : F →+* K) (τ : K →+* L)
    (hτ : ∀ a, ‖τ a‖ = ‖a‖) (x : S → K)
    (subst : MvPolynomial V F → MvPolynomial S F) (v : V) :
    ‖eval (fun i => τ (x i)) (MvPolynomial.map (τ.comp σ) (subst (X v)))‖ =
      ‖eval x (MvPolynomial.map σ (subst (X v)))‖ := by
  rw [towerReceiveEvaluationTransport σ τ x, hτ]

end Q484.HeightGrid
