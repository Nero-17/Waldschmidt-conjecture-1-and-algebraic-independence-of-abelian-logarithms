import Q484.Unnumbered20.OrdinaryRows

namespace Q484.Unnumbered
open MvPolynomial Matrix

/- Q484 lines 4936–4942. Source record in OrdinaryRows, Fan–Wan
2612.01654v1 §9.1 pp.43–44, Thm 9.1 and Lemma 10.1 p.46, proof of
Cor 10.2 p.47. Specialize to a non-CM elliptic curve over ℚ, a nontorsion
rational point and good ordinary reduction. Use k = algebraic numbers
inside K = ℂₚ under the fixed embedding, R₀ = !![1,0;c₀,1], Bp = L⁻¹.
The external premise concerns the two pure directions e₀,e₁ together.
Their images have row weights (1,0),(0,1) independent of the column.
C and F do not enter this step. No independence assertion is imported. -/
theorem u24_FW {k K : Type*} [Field k] [Field K] [Algebra k K]
    (R₀ Bp : Matrix (Fin 2) (Fin 2) K)
    (fw : ∀ (q : MvPolynomial (Fin 2 × Fin 2) k) (d : ℕ) (w : ℕ × ℕ),
      0 < d → q.IsHomogeneous d → IsWeightedHomogeneous ordinaryWeight q w →
      q ≠ 0 → aeval (fun s => (R₀ *ᵥ (Bp *ᵥ Pi.single s.2 1)) s.1) q ≠ 0) :
    (∀ (q : MvPolynomial (Fin 2 × Fin 2) k) (d : ℕ) (w : ℕ × ℕ),
      0 < d → q.IsHomogeneous d → IsWeightedHomogeneous ordinaryWeight q w →
      q ≠ 0 → aeval (fun s => (R₀ * Bp) s.1 s.2) q ≠ 0) ∧
    ((R₀ * Bp) 0 0 ≠ 0 ∧ (R₀ * Bp) 0 1 ≠ 0 ∧
     (R₀ * Bp) 1 0 ≠ 0 ∧ (R₀ * Bp) 1 1 ≠ 0) := by
  have cols : (fun s : Fin 2 × Fin 2 => (R₀ *ᵥ (Bp *ᵥ Pi.single s.2 1)) s.1) =
      (fun s => (R₀ * Bp) s.1 s.2) := by
    funext s
    rw [mulVec_mulVec, mulVec_single_one]
    rfl
  rw [cols] at fw
  have nz (i j : Fin 2) : (R₀ * Bp) i j ≠ 0 := by
    simpa only [aeval_X] using fw (X (i,j)) 1 (ordinaryWeight (i,j)) Nat.one_pos
      (isHomogeneous_X k _) (isWeightedHomogeneous_X k ordinaryWeight _) (X_ne_zero _)
  exact ⟨fw,nz 0 0,nz 0 1,nz 1 0,nz 1 1⟩
end Q484.Unnumbered
