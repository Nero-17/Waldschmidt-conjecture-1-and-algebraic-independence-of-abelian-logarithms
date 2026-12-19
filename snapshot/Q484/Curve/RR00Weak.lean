import Q484.Curve.StollDivisor

namespace Q484.Curve

theorem rr00Weak {X : Type*} (l : (X →₀ ℤ) → ℕ) (R : X →₀ ℤ) (g : ℕ)
    (eff : ∀ d : X →₀ ℤ, (∀ x, 0 ≤ d x) →
      (l d : ℤ) - l (R - d) = stollDegree d + 1 - (g : ℤ))
    (step : ∀ d x, l (d + Finsupp.single x 1) ≤ l d + 1)
    (d : X →₀ ℤ) : stollDegree d + 1 - (g : ℤ) ≤ (l d : ℤ) := by
  classical
  have descend (D : X →₀ ℤ) (x : X) (n : ℕ)
      (h : stollDegree (D + Finsupp.single x (n : ℤ)) + 1 - (g : ℤ) ≤
        (l (D + Finsupp.single x (n : ℤ)) : ℤ)) :
      stollDegree D + 1 - (g : ℤ) ≤ (l D : ℤ) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [Nat.cast_succ, Finsupp.single_add, ← add_assoc, map_add stollDegree] at h
      have one : stollDegree (Finsupp.single x 1) = 1 := by
        change (Finsupp.single x (1 : ℤ)).sum (fun _ n => n) = 1
        simp
      rw [one] at h
      have bound := step (D + Finsupp.single x (n : ℤ)) x
      apply ih
      omega
  suffices ∀ S : Finset X, ∀ D : X →₀ ℤ, (∀ x ∉ S, 0 ≤ D x) →
      stollDegree D + 1 - (g : ℤ) ≤ (l D : ℤ) by
    apply this d.support d
    intro x hx
    simp [Finsupp.notMem_support_iff.mp hx]
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro D h
    have eq := eff D (fun x => h x (Finset.notMem_empty x))
    omega
  | @insert x S _ ih =>
    intro D h
    apply descend D x (-D x).toNat
    apply ih
    intro y hy
    by_cases e : y = x
    · subst y
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · simpa [Finsupp.single_apply, e, Ne.symm e] using
        h y (by simp [e, hy])

#print axioms rr00Weak

end Q484.Curve
