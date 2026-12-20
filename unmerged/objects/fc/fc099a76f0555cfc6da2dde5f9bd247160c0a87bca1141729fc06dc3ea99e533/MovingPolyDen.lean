import Q484.HeightGrid.MarkProductIntegral
import Q484.General.MovingGlobal
import Q484.Smooth.JetLetterDen
namespace Q484.HeightGrid
open Q484.General Q484.Smooth Q484.Compression MvPolynomial
open scoped Classical NumberField Kronecker
set_option maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency true
variable {V K : Type} [Field K] [NumberField K]
private theorem intC {c : ℕ} {x : K}
    (h : (c:K)*x ∈ (integralClosure ℤ K).toSubring) :
    clearsGrid c (C x : MvPolynomial V K) := by
  let z : 𝓞 K := ⟨_,h⟩
  refine ⟨C z,?_⟩
  rw [map_C,← map_mul]
  rfl

private theorem seriesPolyDen {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I (MvPolynomial V K)) (c T : ℕ)
    (ha : ∀ i j, clearsGrid c (A i j)) (i j : I) :
    clearsGrid (c^T * T.factorial) (movingSeries T A i j) := by
  have hp (n : ℕ) (x y : I) : clearsGrid (c^n) ((A^n) x y) := by
    induction n generalizing x y with
    | zero =>
      rw [pow_zero,pow_zero,Matrix.one_apply]
      split
      · exact ⟨1,by simp⟩
      · exact ⟨0,by simp⟩
    | succ n ih =>
      rw [pow_succ,pow_succ,Matrix.mul_apply]
      exact clearsGrid.sum _ _ _ (fun z _ => (ih x z).mul (ha z y))
  rw [movingSeries,Matrix.sum_apply]
  apply clearsGrid.sum
  intro n hn
  rw [Matrix.smul_apply,smul_eq_mul,mul_comm (C _)]
  have hc : clearsGrid n.factorial (C ((n.factorial:K)⁻¹) : MvPolynomial V K) := by
    refine ⟨1,?_⟩
    rw [← map_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),map_one,map_one]
  have h := (Finset.mem_range.mp hn).le
  exact ((hp n i j).mul hc).dvd (Nat.mul_dvd_mul (pow_dvd_pow c h) (Nat.factorial_dvd_factorial h))

private theorem phasePolyDen {σ : Type} [Fintype σ] [DecidableEq σ]
    (full : Finset σ) (m L : ℕ) (v : σ → MvPolynomial V K)
    (c : ℕ) (hv : ∀ j, clearsGrid c (v j)) (x y : RetainedBox full m L) :
    clearsGrid c (movingPhase full m L v x y) := by
  rw [movingPhase,Matrix.of_apply,Finset.sum_mul,coeff_sum]
  apply clearsGrid.sum
  intro a _
  rw [mul_assoc,coeff_C_mul,MvPolynomial.X,monomial_mul_monomial,coeff_monomial]
  split
  · simp only [mul_one]; exact hv a
  · exact ⟨0,by simp⟩

private theorem fourierPolyDen {G C₀ A J : Type} [Group G] [Fintype G] [DecidableEq G]
    [Fintype C₀] [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
    (χ : C₀ → G →* Kˣ) (μ : A → C₀ → K)
    (hμ : ∀ a b, ∃ n : ℕ, n ≠ 0 ∧ μ a b ^ n = 1)
    (c T : ℕ) (M : Matrix ((A × G) × J) ((A × G) × J) (MvPolynomial V K))
    (hm : ∀ i j, clearsGrid c (M i j)) (i j : (A × G) × J) :
    clearsGrid (Fintype.card G * c^T * T.factorial)
      (((finiteJetK J (fun a => jetFourierPhase χ (μ a))).map (C (σ:=V)) *
      movingSeries T M) i j) := by
  rw [Nat.mul_assoc,Matrix.mul_apply]
  exact clearsGrid.sum _ _ _ (fun z _ => clearsGrid.mul
    (intC (V:=V) (finiteJetK_den χ μ hμ i z)) (seriesPolyDen M c T hm z j))

theorem movingPolyDen {σ G C₀ R α : Type} [Group G] [Fintype G]
    [DecidableEq G] [Fintype C₀] [Fintype σ] [DecidableEq σ]
    [Fintype R] [DecidableEq R] [Fintype α] {d : ℕ}
    (full : Finset σ) (m L J : ℕ) (v : α → σ → MvPolynomial V K)
    (w : α → R → List (Fin d)) (χ : C₀ → G →* Kˣ) (μ : RetainedBox full m L → C₀ → K)
    (hμ : ∀ a b, ∃ n : ℕ, n ≠ 0 ∧ μ a b ^ n = 1)
    (c : ℕ) (hv : ∀ i j, clearsGrid c (v i j))
    (i j : (RetainedBox full m L × G) × (R → JetIndex d J)) :
    let T := L + full.card*(m-1)
    clearsGrid (Fintype.card G * c^T * T.factorial) (movingJet full m L J v w χ μ i j) := by
  intro T
  unfold movingJet
  refine fourierPolyDen χ μ hμ c T _ ?_ i j
  intro x y
  rw [Matrix.sum_apply]
  apply clearsGrid.sum
  intro t _
  rw [Matrix.kronecker_apply,Matrix.kronecker_apply,Matrix.map_apply]
  change clearsGrid c (movingPhase full m L (v t) x.1.1 y.1.1 *
      (1 : Matrix G G (MvPolynomial V K)) x.1.2 y.1.2 *
      C (tensorJetWord K J (w t) x.2 y.2))
  rw [Matrix.one_apply]
  split
  · rw [mul_one]
    have ht : clearsGrid 1 (C (tensorJetWord K J (w t) x.2 y.2) : MvPolynomial V K) := by
      refine intC (x:=tensorJetWord K J (w t) x.2 y.2) (c:=1) ?_
      rw [Nat.cast_one,one_mul,tensorJetWord,Matrix.of_apply]
      exact (integralClosure ℤ K).toSubring.prod_mem
        (fun r _ => jetPartialWord_mem _ J (w t r) _ _)
    simpa only [mul_one] using (phasePolyDen full m L (v t) c (hv t) x.1.1 y.1.1).mul ht
  · exact ⟨0,by simp⟩
#print axioms movingPolyDen
end Q484.HeightGrid





