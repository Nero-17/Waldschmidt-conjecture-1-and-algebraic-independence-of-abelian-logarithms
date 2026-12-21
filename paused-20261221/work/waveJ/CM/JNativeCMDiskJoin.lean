import JACMJoin

namespace Q484.JointCrystal

variable {K A : Type*} [NormedField K] [CharZero K] [CompleteSpace K]
  [CommRing A] [Algebra K A]

theorem cmNormalizedLog_uniform_disk
    (hu : ∀ u v : K, ‖u+v‖ ≤ max ‖u‖ ‖v‖)
    (M P : ℝ) (hM : 1 ≤ M) (hP : 1 ≤ P)
    (hf : ∀ n : ℕ, ‖(n.factorial : K)⁻¹‖ ≤ P^n)
    (D : Derivation K A A) (X Y b : A) (g : K)
    (hX : D X = Y) (hY : D Y = 6 * X^2 - algebraMap K A (g/2))
    (hb : D b = X) (hg : ‖g/2‖ ≤ M) :
    ∃ r : ℝ, 0 < r ∧ ∀ (v : A →ₐ[K] K) (q t : K) (L Z : ℕ → K),
      v b = t - Z 0 →
      (∀ n : ℕ, ((n + 1 : ℕ) : K) * L (n + 1) = Z n) →
      (∀ n : ℕ, ((n + 1 : ℕ) : K) * Z (n + 1) =
        -(v ((D.toLinearMap ^ n) X) / (n.factorial : K))) →
      ‖v X‖ ≤ M → ‖v Y‖ ≤ M → ‖v b‖ ≤ M → ‖q‖ < r →
      Summable (fun n => cmNormalizedLogCoeffs L t n * q^n) ∧
      ∀ ε : K, ‖ε‖ ≤ 1 →
        Summable (fun n : ℕ =>
          (ε * (∑' j, cmNormalizedLogCoeffs L t j * q^j))^n / (n.factorial : K)) := by
  obtain ⟨r, hr, h⟩ := cmHpLog_exp_disk hu M P hM hP hf
  refine ⟨r, hr, ?_⟩
  intro v q t L Z hinit hL hZ hx hy hv hq
  rw [cmNormalizedLog_eq_hpLog D v X Y b g t L Z hX hY hb hinit hL hZ]
  exact h (v X) (v Y) (v b) g q hx hy hv hg hq

end Q484.JointCrystal
