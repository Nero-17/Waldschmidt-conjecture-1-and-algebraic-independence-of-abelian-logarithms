import Q484.HeightFull.DivisionIntegralAll

namespace Q484.Height
open Filter Topology
noncomputable section

variable {T : Type} [Fintype T]

theorem division_slope_sum {K : Type} [Field K] [Algebra K ℂ] (N : ℕ)
    (card : Fintype.card T + 1 = N^2) (ζ : ℂ → ℂ) (z t : ℂ) (v : T → ℂ)
    (m : T → K) (b b₀ : K)
    (dist : ζ z + ∑ i, (ζ (z+v i)-ζ (v i)) = (N:ℂ)*ζ (N*z))
    (add : ∀ i, ζ (z+v i) = ζ z + ζ (v i) + algebraMap K ℂ (m i))
    (base : algebraMap K ℂ b = t-ζ z)
    (target : algebraMap K ℂ b₀ = N*t-ζ (N*z)) :
    ∑ i, m i = (N:K)^2*b-N*b₀ := by
  apply (algebraMap K ℂ).injective
  rw [map_sum,map_sub,map_mul,map_pow,map_natCast,base,map_mul,map_natCast,target]
  simp only [add,add_right_comm (ζ z) (ζ _),add_sub_cancel_right,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at dist
  have e : (Fintype.card T : ℂ) + 1 = (N:ℂ)^2 := by exact_mod_cast card
  linear_combination dist - ζ z * e

theorem division_sigma_product_deriv (S ζ : ℂ → ℂ) (z : ℂ) (v : T → ℂ)
    (ds : ∀ i, HasDerivAt S (ζ (z+v i)*S (z+v i)) (z+v i)) :
    HasDerivAt (fun w => ∏ i, S (w+v i)) ((∑ i, ζ (z+v i))*(∏ i, S (z+v i))) z := by
  classical
  suffices ∀ s : Finset T, HasDerivAt (fun w => ∏ i ∈ s, S (w+v i))
      ((∑ i ∈ s, ζ (z+v i))*(∏ i ∈ s, S (z+v i))) z from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp; exact hasDerivAt_const _ _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    have e := ((ds i).comp z ((hasDerivAt_id' z).add_const (v i))).mul ih
    convert e using 1
    · rfl
    simp only [Function.comp_apply]
    ring

theorem division_zeta_distribution (N : ℕ) (S ζ : ℂ → ℂ) (z : ℂ) (v : T → ℂ)
    (c : ℂ) (nz : S (N*z) ≠ 0)
    (ds : ∀ x, S x ≠ 0 → HasDerivAt S (ζ x*S x) x)
    (hz : S z ≠ 0) (hv : ∀ i, S (z+v i) ≠ 0)
    (product : ∀ᶠ w in 𝓝 z, S (N*w) =
      c * Complex.exp (-(∑ i, ζ (v i))*w) * S w * ∏ i, S (w+v i)) :
    ζ z + ∑ i, (ζ (z+v i)-ζ (v i)) = (N:ℂ)*ζ (N*z) := by
  have lhs := (ds _ nz).comp z ((hasDerivAt_id' z).const_mul (N:ℂ))
  have rhs := (((((hasDerivAt_id' z).const_mul (-(∑ i, ζ (v i)))).cexp).const_mul c).mul
    (ds _ hz)).mul (division_sigma_product_deriv S ζ z v (fun i => ds _ (hv i)))
  have H := lhs.unique (rhs.congr_of_eventuallyEq product)
  apply mul_right_cancel₀ nz
  rw [Finset.sum_sub_distrib,product.self_of_nhds]
  rw [product.self_of_nhds] at H
  simp only [Pi.mul_apply] at H
  linear_combination -H


theorem division_sum_from_product {K : Type} [Field K] [Algebra K ℂ] (N : ℕ)
    (card : Fintype.card T + 1 = N^2) (S ζ : ℂ → ℂ) (z t : ℂ) (v : T → ℂ)
    (m : T → K) (b b₀ : K)
    (c : ℂ) (nz : S (N*z) ≠ 0)
    (ds : ∀ x, S x ≠ 0 → HasDerivAt S (ζ x*S x) x)
    (hz : S z ≠ 0) (hv : ∀ i, S (z+v i) ≠ 0)
    (product : ∀ᶠ w in 𝓝 z, S (N*w) =
      c * Complex.exp (-(∑ i, ζ (v i))*w) * S w * ∏ i, S (w+v i))
    (add : ∀ i, ζ (z+v i) = ζ z + ζ (v i) + algebraMap K ℂ (m i))
    (base : algebraMap K ℂ b = t-ζ z)
    (target : algebraMap K ℂ b₀ = N*t-ζ (N*z)) :
    ∑ i, m i = (N:K)^2*b-N*b₀ :=
  division_slope_sum N card ζ z t v m b b₀
    (division_zeta_distribution N S ζ z v c nz ds hz hv product) add base target

end
end Q484.Height
