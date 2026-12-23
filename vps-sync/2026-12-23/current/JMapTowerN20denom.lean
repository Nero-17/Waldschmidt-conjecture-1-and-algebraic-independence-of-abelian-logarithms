import Q484.Height.BernardiModel
import Q484.Height.BernardiRatio
namespace Q484.Height
theorem BernardiModel.n20denom {G : Type*} [AddCommGroup G]
    {W : WeierstrassCurve.Affine ℚ} {x y : G → ℚ}
    (M : BernardiModel W x y) (d : G → ℕ)
    (hd : ∀ A, A ≠ 0 → 0 < d A) (den : ∀ A, A ≠ 0 → (x A).den = (d A)^2)
    (A B : G) (ha : A ≠ 0) (hb : B ≠ 0) (hab : A ≠ B) (hn : A ≠ -B)
    (P : W.Equation (x A) (y A)) (Q : W.Equation (x B) (y B)) (hne : x A ≠ x B)
    (hp : x (A+B) = W.addX (x A) (x B) (W.slope (x A) (x B) (y A) (y B)))
    (hm : x (A-B) = W.addX (x A) (x B) (W.slope (x A) (x B) (y A) (W.negY (x B) (y B))))
    : |x A - x B| = (d (A+B) : ℚ) * d (A-B) / ((d A : ℚ)^2 * (d B : ℚ)^2) := by
  have plus : A+B ≠ 0 := fun e => hn (eq_neg_of_add_eq_zero_left e)
  have minus := sub_ne_zero.mpr hab
  have h₁ : (0 : ℚ) < d (A+B) := by exact_mod_cast hd _ plus
  have h₂ : (0 : ℚ) < d (A-B) := by exact_mod_cast hd _ minus
  have h₃ : (0 : ℚ) < d A := by exact_mod_cast hd _ ha
  have h₄ : (0 : ℚ) < d B := by exact_mod_cast hd _ hb
  obtain ⟨ε,hε,h⟩ := bernardi_ratio (d (A+B)) (d (A-B)) (d A) (d B)
    (x B - x A) (x B - x A) h₁.ne' h₂.ne' h₃.ne' h₄.ne' (sub_ne_zero.mpr hne.symm)
    (M.order d hd den A B ha hb hab hn P Q hne hp hm) (by simp)
  simp only [Rat.cast_id] at h
  have he : |ε| = 1 := by
    rcases sq_eq_one_iff.mp hε with e | e <;> simp [e]
  have hh := congrArg abs h
  rw [abs_of_pos (div_pos (mul_pos h₁ h₂) (mul_pos (pow_pos h₃ 2) (pow_pos h₄ 2))),
    abs_mul,he,one_mul,abs_sub_comm (x B) (x A)] at hh
  exact hh.symm
end Q484.Height
