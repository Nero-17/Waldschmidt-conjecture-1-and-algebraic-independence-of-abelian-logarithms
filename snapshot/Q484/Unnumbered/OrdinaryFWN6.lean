import Q484.Unnumbered.OrdinaryRealN6

namespace Q484.Unnumbered
open Matrix MvPolynomial

/-- Restrict Fan–Wan 9.1 on the enlarged tuple of 10.1 to the two
pure pairs of Corollary 10.2, in the order (row, pure copy). -/
theorem ordinaryFWN6 {K k σ : Type*} [Field K] [Field k] [Algebra k K]
    (c : K) (Bp C F U V G : Matrix (Fin 2) (Fin 2) K)
    (detBp : Bp.det = 1) (hV : IsUnit V)
    (canonical : C * U = U * G) (actual : F * V = V * G)
    (same : Bp * V = U)
    (a : Fin 2 → K) (slope : K → ℝ) (hs : slope (a 0) ≠ slope (a 1))
    (cm : !![1,0;c,1] * C = diagonal a * !![1,0;c,1])
    (x : σ → K) (wt : σ → ℕ × ℕ) (e : Fin 2 × Fin 2 ↪ σ)
    (hw : wt ∘ e = ordinaryWeight)
    (cols : ∀ i j, x (e (i,j)) =
      (!![1,0;c,1] *ᵥ (Bp *ᵥ Pi.single j 1)) i)
    (fw : ∀ (q : MvPolynomial σ k) (d : ℕ) (w : ℕ × ℕ),
      0 < d → q.IsHomogeneous d → IsWeightedHomogeneous wt q w →
      q ≠ 0 → aeval x q ≠ 0) :
    let R := !![1,0;c,1] * Bp
    (∀ i j, R i j ≠ 0) ∧
    AlgebraicIndependent k (fun i => R i 0 / R i 1) ∧
    (∀ i, (R i) ᵥ* F = a i • R i) ∧
    (∀ (v : Fin 2 → K) (t : K), v ≠ 0 → v ᵥ* F = t • v →
      ∃ i, t = a i ∧ ∃ b : K, b ≠ 0 ∧ v = b • R i ∧
        (∀ j, v j ≠ 0) ∧ v 0 / v 1 = R i 0 / R i 1) := by
  classical
  refine ordinaryRealN6 (k := k) c Bp C F U V G detBp hV canonical actual same
    a slope hs cm ?_
  intro q d w hd hq hwt hn
  have hw' : IsWeightedHomogeneous wt (rename e q) w := by
    intro m hm
    have hm' := mem_support_iff.mpr hm
    rw [support_rename_of_injective e.injective] at hm'
    obtain ⟨n, hn', rfl⟩ := Finset.mem_image.mp hm'
    rw [← hwt (mem_support_iff.mp hn'), ← hw]
    unfold Finsupp.weight
    simp
  have ht := fw (rename e q) d w hd hq.rename_isHomogeneous hw'
    (fun hz => hn ((rename_eq_zero_iff_of_injective q e.injective).mp hz))
  have he : x ∘ e = fun s => (!![1,0;c,1] * Bp) s.1 s.2 := by
    funext s
    rcases s with ⟨i,j⟩
    rw [Function.comp_apply, cols, Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [aeval_rename, he] at ht
  exact ht

#print axioms ordinaryFWN6
end Q484.Unnumbered
