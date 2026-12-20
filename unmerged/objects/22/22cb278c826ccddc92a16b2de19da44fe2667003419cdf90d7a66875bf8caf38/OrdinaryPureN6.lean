import Q484.Unnumbered.OrdinaryFWN6

namespace Q484.Unnumbered
open Matrix MvPolynomial

theorem ordinaryPureN6 {K k σ : Type*} [Field K] [Field k] [Algebra k K]
    (c : K) (Bp C F U V G : Matrix (Fin 2) (Fin 2) K)
    (detBp : Bp.det = 1) (hV : IsUnit V)
    (canonical : C * U = U * G) (actual : F * V = V * G)
    (same : Bp * V = U)
    (a : Fin 2 → K) (slope : K → ℝ) (hs : slope (a 0) ≠ slope (a 1))
    (cm : !![1,0;c,1] * C = diagonal a * !![1,0;c,1])
    (rest : σ → K) (weights : σ → ℕ × ℕ)
    (fw : ∀ (q : MvPolynomial (σ ⊕ (Fin 2 × Fin 2)) k) (d : ℕ) (w : ℕ × ℕ),
      0 < d → q.IsHomogeneous d →
      IsWeightedHomogeneous (Sum.elim weights ordinaryWeight) q w →
      q ≠ 0 → aeval (Sum.elim rest (fun s => (!![1,0;c,1] * Bp) s.1 s.2)) q ≠ 0) :
    let R := !![1,0;c,1] * Bp
    (∀ i j, R i j ≠ 0) ∧
    AlgebraicIndependent k (fun i => R i 0 / R i 1) ∧
    (∀ i, (R i) ᵥ* F = a i • R i) ∧
    (∀ (v : Fin 2 → K) (t : K), v ≠ 0 → v ᵥ* F = t • v →
      ∃ i, t = a i ∧ ∃ b : K, b ≠ 0 ∧ v = b • R i ∧
        (∀ j, v j ≠ 0) ∧ v 0 / v 1 = R i 0 / R i 1) := by
  refine ordinaryFWN6 (k := k) c Bp C F U V G detBp hV canonical actual same a slope hs cm
    (Sum.elim rest (fun s : Fin 2 × Fin 2 => (!![1,0;c,1] * Bp) s.1 s.2))
    (Sum.elim weights ordinaryWeight) ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩ rfl ?_ fw
  intro i j
  change (!![1,0;c,1] * Bp) i j = _
  rw [Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

#print axioms ordinaryPureN6
end Q484.Unnumbered
