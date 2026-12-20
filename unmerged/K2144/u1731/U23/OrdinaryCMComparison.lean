import Q484.Unnumbered20.OrdinaryRows

namespace Q484.Unnumbered
open Matrix MvPolynomial
variable {K k : Type*} [Field K] [Field k] [Algebra k K]

theorem ordinary_commuting_CM (R B C F M : Matrix (Fin 2) (Fin 2) K)
    (hr : IsUnit R) (hb : IsUnit B)
    (b : Fin 2 → K) (simple : Function.Injective b)
    (eigen : R * M = diagonal b * R) (comm : M * C = C * M)
    (nonscalar : ∀ t : K, C ≠ diagonal (fun _ => t))
    (S T Φ : Matrix (Fin 2) (Fin 2) K) (hs : IsUnit S)
    (coordinate : S * B = T) (left : Φ * S = S * C) (right : Φ * T = T * F)
    (weighted : ∀ (q : MvPolynomial (Fin 2 × Fin 2) k) (d : ℕ) (w : ℕ × ℕ),
      0 < d → q.IsHomogeneous d → IsWeightedHomogeneous ordinaryWeight q w →
      q ≠ 0 → aeval (fun s => (R * B) s.1 s.2) q ≠ 0) :
    (∀ i j, (R * B) i j ≠ 0) ∧
    AlgebraicIndependent k (fun i => (R * B) i 0 / (R * B) i 1) ∧
    ∃ a : Fin 2 → K, Function.Injective a ∧
      (∀ i, ((R * B) i) ᵥ* F = a i • (R * B) i) ∧
      (∀ (x : Fin 2 → K) (t : K), x ≠ 0 → x ᵥ* F = t • x →
        ∃ i, t = a i ∧ ∃ c : K, x = c • (R * B) i) := by
  have transport : C * B = B * F := by
    apply (show Function.Injective (fun X : Matrix (Fin 2) (Fin 2) K => S * X) from by
      intro X Y h
      have e := congrArg (fun Z => S⁻¹ * Z) h
      simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hs), one_mul] using e)
    change S * (C * B) = S * (B * F)
    rw [← Matrix.mul_assoc, ← left, Matrix.mul_assoc, coordinate, right,
      ← Matrix.mul_assoc S B, coordinate]
  let D := R * C * R⁻¹
  have cancel : R⁻¹ * R = 1 :=
    Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hr)
  have back : D * R = R * C := by
    unfold D
    rw [Matrix.mul_assoc, cancel, mul_one]
  have commute : diagonal b * D = D * diagonal b := by
    apply (show Function.Injective (fun X : Matrix (Fin 2) (Fin 2) K => X * R) from by
      intro X Y h
      have e := congrArg (fun Z => Z * R⁻¹) h
      simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hr), mul_one] using e)
    change diagonal b * D * R = D * diagonal b * R
    rw [Matrix.mul_assoc (diagonal b) D R, back, ← Matrix.mul_assoc, ← eigen, Matrix.mul_assoc,
      comm, ← Matrix.mul_assoc, Matrix.mul_assoc D, ← eigen, ← Matrix.mul_assoc D, back]
  let a : Fin 2 → K := fun i => D i i
  have diag : D = diagonal a := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [a]
    simp only [Matrix.diagonal_apply, if_neg hij]
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) K => X i j) commute
    change (diagonal b * D) i j = (D * diagonal b) i j at h
    rw [diagonal_mul, mul_diagonal] at h
    exact (mul_eq_zero.mp (show (b i - b j) * D i j = 0 by
      rw [sub_mul, h, mul_comm, sub_self])).resolve_left (sub_ne_zero.mpr (simple.ne hij))
  have cm : R * C = diagonal a * R := by rw [← diag, back]
  have inj : Function.Injective a := by
    intro i j h
    by_contra hne
    have constant : a = fun _ => a i := by
      funext l
      have hli : l = i ∨ l = j := by omega
      rcases hli with rfl | rfl
      · rfl
      · exact h.symm
    apply nonscalar (a i)
    apply (show Function.Injective (fun X : Matrix (Fin 2) (Fin 2) K => R * X) from by
      intro X Y h
      have e := congrArg (fun Z => R⁻¹ * Z) h
      simpa only [← Matrix.mul_assoc, cancel, one_mul] using e)
    change R * C = R * diagonal (fun _ => a i)
    rw [cm, show diagonal a = diagonal (fun _ => a i) by exact congrArg diagonal constant]
    ext u v
    rw [diagonal_mul, mul_diagonal, mul_comm]
  obtain ⟨nz, ai, lines, allRows⟩ := ordinary_eigenrows R B C F hr hb a inj cm transport weighted
  exact ⟨nz, ai, a, inj, lines, allRows⟩

end Q484.Unnumbered


