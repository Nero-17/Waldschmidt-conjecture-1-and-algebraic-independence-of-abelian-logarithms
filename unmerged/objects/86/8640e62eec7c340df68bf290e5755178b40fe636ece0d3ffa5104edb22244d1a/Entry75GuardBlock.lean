import Q484.SingleCrystal.DyadicStreamBlock
namespace Q484.SingleCrystal
open Q484.Tensor Q484.HeightGrid Q484.Smooth NumberField MvPolynomial
open scoped Classical
set_option maxHeartbeats 1200000
theorem streamGuardBlock (receiving : Prop) {F X V Z Ξ W : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
    (P : W → Z → Matrix X X (MvPolynomial V F)) (raw : Z → Matrix X X F)
    {k d : ℕ} {M prec δ cost mass : ℝ} {D : Ideal (𝓞 F)}
    (hD : D ≠ ⊥) (hcost : normalizedLogNorm D ≤ cost)
    (hd : ∀ w z i j, (P w z i j).totalDegree ≤ d)
    (hc : ∀ w z i j, gridIdealClear D (P w z i j))
    (ha : ∀ w (τ : F →ₐ[ℚ] ℂ) z i, ∑ j, nodeMass τ 1 (P w z i j) ≤ mass)
    {K : W → Type} [∀ w, NormedField (K w)] [∀ w, IsUltrametricDist (K w)]
    (σ : ∀ w, F →+* K w) (x : ∀ w, V → K w)
    (hp : (∀ w z i j, ‖σ w (raw z i j)‖ ≤ (2:ℝ)^M) ∧
      (receiving → ∀ w z i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*δ)) (σ w (raw z i j))
      (eval (x w) (MvPolynomial.map (σ w) (P w z i j)))))
    (hm : 0 ≤ M) (hslack : M*k ≤ 40*(δ-prec))
    (expand : Ξ → List Z) (hl : ∀ a, (expand a).length ≤ k)
    (R : Ξ → Matrix X X F) (hR : ∀ a, R a = ((expand a).map raw).prod) :
    let Q := fun w a => ((expand a).map (P w)).prod
    D^k ≠ ⊥ ∧ normalizedLogNorm (D^k) ≤ k*cost ∧
    (∀ w a i j, (Q w a i j).totalDegree ≤ k*d) ∧
    (∀ w a i j, gridIdealClear (D^k) (Q w a i j)) ∧
    (∀ w (τ : F →ₐ[ℚ] ℂ) a i, ∑ j, nodeMass τ 1 (Q w a i j) ≤ (max 1 mass)^k) ∧
    (∀ w a i j, ‖σ w (R a i j)‖ ≤ (2:ℝ)^(M*(k+1))) ∧
    (receiving → ∀ w a i j, localPair ((2:ℝ)^(M*(k+1))) ((2:ℝ)^(-40*prec)) (σ w (R a i j))
      (eval (x w) (MvPolynomial.map (σ w) (Q w a i j)))) := by
  intro Q
  refine ⟨pow_ne_zero k hD,?_,fun w a i j => (streamWordBound _ (hl a) (hd w) (hc w) i j).1,
    fun w a i j => (streamWordBound _ (hl a) (hd w) (hc w) i j).2,
    fun w τ a i => streamWordMass _ (ha w) _ (hl a) τ i,?_,?_⟩
  · rw [normalizedLogNorm,map_pow,Nat.cast_pow,Real.log_pow,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)
  · intro w a i j
    rw [hR]
    refine (streamWordPair (raw := raw) (P := fun z i j => MvPolynomial.C (raw z i j))
      (σ w) (x w) (expand a) (hl a) hm hslack ?_ i j).1
    intro z i j
    rw [MvPolynomial.map_C, MvPolynomial.eval_C]
    exact ⟨hp.1 w z i j,hp.1 w z i j,by rw [sub_self,norm_zero]; positivity⟩
  · intro hr
    exact (streamBlock P raw hD hcost hd hc ha σ x (hp.2 hr) hm hslack expand hl R hR).2.2.2.2.2

#print axioms streamGuardBlock
end Q484.SingleCrystal
