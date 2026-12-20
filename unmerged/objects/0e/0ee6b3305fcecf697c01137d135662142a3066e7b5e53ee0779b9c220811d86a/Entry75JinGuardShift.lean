import Q484.JointCrystal.Entry75JinGuardPairs
namespace Q484.Height.MarkedProjection
open Q484.Tensor MvPolynomial
open scoped Classical

theorem guardShiftPairs {I F V L S D U : Type} {J : I → Type}
    [Field F] [NormedField L] (q cut : ℕ) (ok : S → Prop) (v : S → Values (F:=F) J)
    (a : S → GuardCoords J (MvPolynomial V F)) (g : D → F →+* L) (pt : D → V → L)
    (shift : D → Equiv.Perm S) (except : D → U → Finset S)
    (h : ∀ d u s, s ∉ except d u →
      let R := fun (n : ℕ) z Q => localPair 1 ((((q:ℝ)^2)⁻¹)^(cut+1))
        ((q:L)^n * g d z) (eval (pt d) (MvPolynomial.map (g d) Q))
      let A := a (shift d s)
      ok s ∧ R (0:ℕ) (v s).X A.X ∧ (∀ i, R 3 ((v s).B i) (A.B i)) ∧
      (∀ i, R 3 ((v s).W i) (A.W i)) ∧ (∀ i, R 6 ((v s).W' i) (A.W' i)) ∧
      (∀ i j, R 0 ((v s).W i - (v s).U i j)⁻¹ (A.inv i j)) ∧
      (∀ i j, R 0 ((v s).Y i j) (A.Y i j)) ∧
      ∀ i j, R 0 ((v s).Y i j)⁻¹ (A.Yinv i j)) :
    ∀ d u s, s ∉ except d u → ∀ k, localPair 1 ((((q:ℝ)^2)⁻¹)^(cut+1))
      (g d ((q:F)^guardWeight J k * guardPure (denom J) (point (ok s) (v s)) k))
      (eval (pt d) (MvPolynomial.map (g d) ((a (shift d s)).approx True k))) := by
  intro d u s hs
  obtain ⟨ho,H⟩ := h d u s hs
  rw [show ok s = True from propext (iff_true_intro ho)]
  refine GuardCoords.toLocalPair (a (shift d s)) True (v s) (fun k => (q:F)^guardWeight J k)
    (by simp [guardWeight]) (g d) (pt d) _ (by positivity) ?_
  intro R _
  simp only [R,map_mul,map_pow,map_natCast]
  exact H

#print axioms guardShiftPairs
end Q484.Height.MarkedProjection
