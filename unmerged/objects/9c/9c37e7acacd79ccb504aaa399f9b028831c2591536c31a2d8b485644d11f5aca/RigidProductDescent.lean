import Q484.HeightFull.RigidAnalyticFrame
import Q484.HeightFull.DivisionDistributionDomain
namespace Q484.Height

/-- Compare two lifts of the same nonzero vector.  The multiplier descends
because the character on the sum is the character on the first variable. -/
theorem rigid_product_descent {G : Type} [AddCommGroup G]
    {Λ quasi : ℤ × ℤ →+ ℂ} (q : ℂ)
    (span : ∀ z : ℂ, ∃ a b : ℝ, z = a * Λ (1,0) + b * Λ (0,1))
    (liesOver : G → ℂ → Prop) (zero : liesOver 0 0)
    (lift : ∀ z, ∃ x, liesOver x z)
    (add : ∀ x y z w, liesOver x z → liesOver y w → liesOver (x+y) (z+w))
    (deck : ∀ x z, liesOver x z → ∀ a, liesOver x (z + Λ a))
    (value : G → ℂ → ℂ) (unit : value 0 0 = 1)
    (nz : ∀ x z, liesOver x z → value x z ≠ 0)
    (shift : ∀ x z, liesOver x z → ∀ a, value x (z + Λ a) =
      value x z * Complex.exp (-(quasi a*q)))
    (D : ℂ → ℂ → ℂ) (smooth : ∀ w, Differentiable ℂ (fun z => D z w))
    (mul : ∀ x y z w, liesOver x z → liesOver y w →
      value (x+y) (z+w) = value x z * value y w * D z w) :
    ∀ x y z w, liesOver x z → liesOver y w → value (x+y) (z+w) = value x z * value y w := by
  have axis : ∀ w, D 0 w = 1 := by
    intro w
    obtain ⟨y,hy⟩ := lift w
    have h := mul 0 y 0 w zero hy
    rw [zero_add,zero_add,unit,one_mul] at h
    exact mul_left_cancel₀ (nz _ _ hy) (h.symm.trans (mul_one _).symm)
  have per : ∀ z w a, D (z + Λ a) w = D z w := by
    intro z w a
    obtain ⟨x,hx⟩ := lift z
    obtain ⟨y,hy⟩ := lift w
    have h := mul x y _ w (deck _ _ hx a) hy
    rw [add_right_comm z (Λ a) w,shift _ _ (add _ _ _ _ hx hy),mul _ _ _ _ hx hy,shift _ _ hx] at h
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (nz _ _ hx) (Complex.exp_ne_zero (-(quasi a*q)))) (nz _ _ hy))
    rw [← h]
    ring
  intro x y z w hx hy
  rw [mul _ _ _ _ hx hy,rigid_multiplier_one (compact_period_domain Λ span) D smooth per axis,mul_one]

#print axioms rigid_product_descent
end Q484.Height
