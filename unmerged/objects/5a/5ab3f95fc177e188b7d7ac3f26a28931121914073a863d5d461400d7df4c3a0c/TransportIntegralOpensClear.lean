import Q484.CrystalFull.TransportIntegralOpens
namespace Q484.Crystal
open Filter
variable {O M : Type*} [CommRing O] [Field M] [Algebra O M]
set_option maxHeartbeats 900000

theorem transport_integral_open_clear (x y : M) (hy : y ≠ 0)
    (v e₀ u : M)
    (hb : (1+v*y⁻¹)*u ∈ Algebra.adjoin O ({x/y,y⁻¹} : Set M))
    (he : e₀*u ∈ Algebra.adjoin O ({x,y} : Set M)) :
    let R := Algebra.adjoin O ({x,y} : Set M)
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set M)
    ∀ᶠ n : ℕ in atTop,
      let e := y^n * (1 + v*y⁻¹) + e₀
      e*u ∈ R ∧ (e*(y⁻¹)^n)*u ∈ S := by
  intro R S
  have h : ∀ᶠ n : ℕ in atTop, (y⁻¹)^n*(e₀*u) ∈ S :=
    transport_integral_homogeneous S x y y⁻¹ (Algebra.subset_adjoin (by simp))
      (by rw [mul_comm,← div_eq_mul_inv]; exact Algebra.subset_adjoin (by simp))
      (by rw [inv_mul_cancel₀ hy]; exact S.one_mem) _ he
  filter_upwards [transport_integral_dehomogenize x y hy _ hb,h] with n hn hs
  intro e
  constructor
  · unfold e
    rw [add_mul,mul_assoc]
    exact R.add_mem hn he
  · have t : y^n*(y⁻¹)^n = 1 := by rw [← mul_pow,mul_inv_cancel₀ hy,one_pow]
    have eq : (e*(y⁻¹)^n)*u = (1+v*y⁻¹)*u+(y⁻¹)^n*(e₀*u) := by
      unfold e
      linear_combination (1+v*y⁻¹)*u*t
    rw [eq]
    exact S.add_mem hb hs

theorem transport_integral_opens_clear (x y : M) (hy : y ≠ 0)
    (v e₀ u w : M) (hv : v ∈ Algebra.adjoin O ({x/y,y⁻¹} : Set M))
    (he₀ : e₀ ∈ Algebra.adjoin O ({x,y} : Set M))
    (hu : (1+v*y⁻¹)*u ∈ Algebra.adjoin O ({x/y,y⁻¹} : Set M))
    (hw : (1+v*y⁻¹)*w ∈ Algebra.adjoin O ({x/y,y⁻¹} : Set M))
    (heu : e₀*u ∈ Algebra.adjoin O ({x,y} : Set M))
    (hew : e₀*w ∈ Algebra.adjoin O ({x,y} : Set M)) :
    let R := Algebra.adjoin O ({x,y} : Set M)
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set M)
    ∀ᶠ n : ℕ in atTop,
      let e := y^n * (1 + v*y⁻¹) + e₀
      e ∈ R ∧ e*u ∈ R ∧ e*w ∈ R ∧ ∃ b : S, (b:M) = e^3 * (y⁻¹)^(n*3) ∧
        IsCoprime (⟨y⁻¹,Algebra.subset_adjoin (by simp)⟩ : S) b ∧
        (b:M)*u ∈ S ∧ (b:M)*w ∈ S := by
  intro R S
  have hb : (1+v*y⁻¹)*1 ∈ S := by
    rw [mul_one]
    exact S.add_mem S.one_mem (S.mul_mem hv (Algebra.subset_adjoin (by simp)))
  have he : e₀*1 ∈ R := by rw [mul_one]; exact he₀
  filter_upwards [transport_integral_opens x y hy v e₀ hv he₀,
    transport_integral_open_clear x y hy v e₀ 1 hb he,
    transport_integral_open_clear x y hy v e₀ u hu heu,
    transport_integral_open_clear x y hy v e₀ w hw hew] with n hn h h₁ h₂
  intro e
  obtain ⟨hem,b,eb,cp⟩ := hn
  have he' : e*(y⁻¹)^n ∈ S := by simpa only [mul_one] using h.2
  refine ⟨hem,h₁.1,h₂.1,b,eb,cp,?_,?_⟩
  · rw [eb,pow_mul,← mul_pow,pow_succ,mul_assoc]
    exact S.mul_mem (S.pow_mem he' 2) h₁.2
  · rw [eb,pow_mul,← mul_pow,pow_succ,mul_assoc]
    exact S.mul_mem (S.pow_mem he' 2) h₂.2

#print axioms transport_integral_opens_clear
end Q484.Crystal
