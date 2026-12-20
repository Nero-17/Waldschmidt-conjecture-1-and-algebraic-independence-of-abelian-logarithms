import DivActual

namespace Q484.JointCrystal

/-- A division point in the larger group descends by correcting any
algebraic lift by a point of the prime torsion subgroup. -/
theorem cm_descend_division_point {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    (j : E →+ F) (inj : Function.Injective j) (p : ℕ)
    (div : Function.Surjective (fun x : E => p • x))
    (tors : ∀ t : F, p • t = 0 → ∃ s : E, j s = t)
    (x : E) (y : F) (hy : p • y = j x) :
    ∃ z : E, p • z = x ∧ j z = y := by
  obtain ⟨a, ha⟩ := div x
  change p • a = x at ha
  obtain ⟨s, hs⟩ := tors (y - j a) (by rw [smul_sub, hy, ← map_nsmul, ha, sub_self])
  have hj : j (s + a) = y := by rw [map_add, hs, sub_add_cancel]
  exact ⟨s + a, inj (by rw [map_nsmul, hj, hy]), hj⟩

theorem cm_descend_analytic_tower {E F I : Type*} [AddCommGroup E] [AddCommGroup F]
    (j : E →+ F) (inj : Function.Injective j)
    (div : ∀ p : Nat.Primes, Function.Surjective (fun x : E => p.val • x))
    (tors : ∀ p : Nat.Primes, ∀ t : F, p.val • t = 0 → ∃ s : E, j s = t)
    (P : I → E) (analytic : Nat.Primes → ℕ → I → F)
    (start : ∀ p i, p.val • analytic p 0 i = j (P i))
    (step : ∀ p k i, p.val • analytic p (k+1) i = analytic p k i) :
    ∃ tower : Nat.Primes → ℕ → I → E,
      (∀ p i, p.val • tower p 0 i = P i) ∧
      (∀ p k i, p.val • tower p (k+1) i = tower p k i) ∧
      ∀ p k i, j (tower p k i) = analytic p k i := by
  have lifts : ∀ p k i, ∃ x : E, j x = analytic p k i := by
    intro p k i
    induction k with
    | zero =>
      obtain ⟨x, _, hx⟩ := cm_descend_division_point j inj p.val (div p)
        (tors p) (P i) _ (start p i)
      exact ⟨x, hx⟩
    | succ k ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨z, _, hz⟩ := cm_descend_division_point j inj p.val (div p)
        (tors p) x _ ((step p k i).trans hx.symm)
      exact ⟨z, hz⟩
  choose tower image using lifts
  refine ⟨tower, ?_, ?_, image⟩
  · intro p i
    apply inj
    rw [map_nsmul, image, start]
  · intro p k i
    apply inj
    rw [map_nsmul, image, image, step]

end Q484.JointCrystal
