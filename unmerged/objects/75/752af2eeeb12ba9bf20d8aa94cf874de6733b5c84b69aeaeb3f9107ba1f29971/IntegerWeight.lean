import Q484.MixedFull.MarkedWeight

namespace Q484.QuantTheta
open Q484.Mixed MvPolynomial
open scoped Classical

theorem integerWeight {F I T Ω S : Type} [Fintype T] [Field F]
    {d : ℕ} (places : Finset S) (Kv : ↥places → Type)
    [∀ v, NontriviallyNormedField (Kv v)] [∀ v, CompleteSpace (Kv v)] [∀ v, CharZero (Kv v)]
    [∀ v, IsUltrametricDist (Kv v)]
    (embed : ∀ v, F →+* Kv v) (point : ∀ v, I ⊕ T → Kv v)
    (p : ℕ) (prime : p.Prime) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hsmall : ∀ v, ‖(p : Kv v)‖ < 1) (hrp : ∀ v, r^(p-1) ≤ ‖(p : Kv v)‖)
    (hu : ∀ v i, ‖point v (.inr i)‖ ≤ r/2) (χ : Ω → T → ℤ)
    (t : Fin d) (w : Ω → Fin d → ℤ) {B : ℝ} (hBr : 1 ≤ B*r) :
    let φ := fun v => (eval (point v)).comp (MvPolynomial.map (embed v))
    let W := fun u => markedWeight I (χ u) t (fun j => (w u j : F))
    (∀ v u i, φ v (W u i) = embed v (w u i : F) -
      (if i = t then ∑ j, (χ u j : Kv v) * point v (.inr j) else 0)) ∧
    (∀ v u i, ‖φ v (W u i)‖ ≤ B*r) := by
  intro φ W
  have hW (v : ↥places) (u : Ω) (i : Fin d) :
      φ v (W u i) = embed v (w u i : F) -
        (if i = t then ∑ j, (χ u j : Kv v) * point v (.inr j) else 0) := by
    have he : Sum.elim (point v ∘ Sum.inl) (point v ∘ Sum.inr) = point v := by
      funext a
      cases a <;> rfl
    have h := markedWeight_eval (embed v) (point v ∘ Sum.inl) (point v ∘ Sum.inr)
      (χ u) t (fun j => (w u j : F)) i
    rw [he] at h
    exact h
  refine ⟨hW,?_⟩
  intro v u i
  rw [hW, map_intCast, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((IsUltrametricDist.norm_intCast_le_one (Kv v) _).trans hBr) ?_)
  rw [norm_neg]
  split
  · have hl : ‖∑ j, (χ u j : Kv v) * point v (.inr j)‖ ≤ r/2 := by
      simpa using (exp_monomial prime (hsmall v) hr hr1 (hrp v) (fun j => point v (.inr j))
        (hu v) (χ u) (show ¬p ∣ 1 from prime.not_dvd_one) 1).1
    exact hl.trans (by linarith)
  · simpa using (zero_le_one.trans hBr)

#print axioms integerWeight
end Q484.QuantTheta
