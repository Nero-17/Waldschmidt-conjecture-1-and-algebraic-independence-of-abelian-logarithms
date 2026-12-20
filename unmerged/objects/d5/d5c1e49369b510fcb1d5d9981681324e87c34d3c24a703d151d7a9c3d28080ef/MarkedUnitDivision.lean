import Q484.HeightFull.MarkedUnitTranslate
import Q484.HeightFull.MarkedUnit

namespace Q484.Height.MarkedUnit
variable {F G B : Type} [Field F] [AddCommGroup G] [AddCommGroup B]
  (p : G →+ B) (κ : p.ker ≃+ Additive Fˣ)
  (W : B → G) (hW : ∀ x, p (W x) = x)
  (v : AbsoluteValue F ℝ)

theorem section_modulus_inv (z : Fˣ) : modulus v z⁻¹ = -modulus v z := by
  have h := modulus_mul v z⁻¹ z
  rw [inv_mul_cancel,show modulus v 1 = 0 by simp [modulus]] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem section_modulus_div (z w : Fˣ) : modulus v (z/w) = modulus v z - modulus v w := by
  rw [div_eq_mul_inv,modulus_mul,section_modulus_inv,sub_eq_add_neg]

theorem section_division_bound (chart : G → B)
    (Y₀ Y : G) (N a : ℕ) (hn : 0 < N) (ha : a ≤ N) (eq : N • Y = a • Y₀)
    {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ y z, |modulus v (sectionError p κ (translatedSection W)
      (translatedSection_proj p W hW) (chart y) (chart z) (chart (y+z)) (p y) (p z))| ≤ D) :
    |modulus v (markedCoordinate p κ W hW Y)| ≤
    |modulus v (sectionUnit p κ (translatedSection W) (translatedSection_proj p W hW)
      (chart Y₀) Y₀)| + 2*D +
    |modulus v (sectionFactor p κ W hW (chart Y) (p Y - chart Y))| := by
  let f : G → ℝ := fun y => modulus v (sectionUnit p κ (translatedSection W)
    (translatedSection_proj p W hW) (chart y) y)
  have hf (x y : G) : |f (x+y) - f x - f y| ≤ D := by
    unfold f
    rw [sectionLaw p κ _ _ (chart x) (chart y),modulus_mul,modulus_mul,
      show ∀ x y z : ℝ, x+y+z-x-y=z by intros; ring]
    exact h x y
  rw [sectionSwitch p κ (translatedSection W) (translatedSection_proj p W hW)
      W hW (chart Y),translatedChange,modulus_mul]
  exact (abs_add_le _ _).trans (add_le_add_left (marked_unit_bound f hd hf Y Y₀ hn ha eq) _)

#print axioms section_division_bound
end Q484.Height.MarkedUnit
