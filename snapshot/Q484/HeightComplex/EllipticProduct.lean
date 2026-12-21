import Q484.HeightComplex.Product

namespace Q484.Height
open MvPolynomial Q484.Smooth
set_option maxHeartbeats 1200000

variable {σ ι X : Type*}

/-- A polynomial on the common chart for every elliptic factor, including the
two factors on which the torus product is empty. -/
theorem hpEllipticProduct [Fintype ι] (Y : MvPolynomial σ ℂ)
    (v : X → σ → ℂ) (L : ι → X → ℂ) {D : ℕ} {H B δ : ℝ}
    (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hL : ∀ i x, ‖L i x‖ ≤ B)
    (hpoly : ∀ i, ∃ p : MvPolynomial σ ℂ, p.totalDegree ≤ D ∧ simplexMass p ≤ H ∧
      ∀ x, ‖eval (v x) p - L i x‖ ≤ δ) :
    ∃ Q : MvPolynomial σ ℂ,
      Q.totalDegree ≤ Y.totalDegree + Fintype.card ι * D ∧
      simplexMass Q ≤ simplexMass Y * H ^ Fintype.card ι ∧
      ∀ x, ‖eval (v x) Q‖ ≤ ‖eval (v x) Y‖ * (B + δ)^Fintype.card ι ∧
        ‖eval (v x) Q - eval (v x) Y * ∏ i, L i x‖ ≤
          ‖eval (v x) Y‖ * (Fintype.card ι * δ * (B + δ)^Fintype.card ι) := by
  classical
  choose p hd hm he using hpoly
  have hdeg (s : Finset ι) : (∏ i ∈ s, p i).totalDegree ≤ s.card * D := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add (hd i) ih)
  refine ⟨Y * ∏ i, p i, (totalDegree_mul _ _).trans
    (Nat.add_le_add_left (hdeg Finset.univ) _), ?_, ?_⟩
  · refine (simplexMass_mul _ _).trans (mul_le_mul_of_nonneg_left
      ((simplexMass_prod _ _).trans ?_) (simplexMass_nonneg _))
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => simplexMass (p i))
      (g := fun _ => H) (fun _ _ => simplexMass_nonneg _) (fun i _ => hm i)
  · intro x
    have h (i : ι) : ‖eval (v x) (p i)‖ ≤ B + δ := by
      have h₁ := norm_sub_le_norm_sub_add_norm_sub (eval (v x) (p i)) (L i x) 0
      simp only [sub_zero] at h₁
      linarith [he i x, hL i x]
    rw [map_mul, map_prod, norm_mul, ← mul_sub, norm_mul]
    constructor
    · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [norm_prod]
      simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => ‖eval (v x) (p i)‖)
        (g := fun _ => B + δ) (fun _ _ => norm_nonneg _) (fun i _ => h i)
    · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact hpProductError Finset.univ (fun i => eval (v x) (p i)) (fun i => L i x)
        (show 1 ≤ B + δ by linarith) hδ (fun i _ => h i)
        (fun i _ => (hL i x).trans (le_add_of_nonneg_right hδ)) (fun i _ => he i x)

#print axioms hpEllipticProduct
end Q484.Height
