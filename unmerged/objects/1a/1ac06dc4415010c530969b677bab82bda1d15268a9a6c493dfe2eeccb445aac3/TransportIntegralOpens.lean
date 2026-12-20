import Q484.CrystalFull.TransportInfinityUnit
namespace Q484.Crystal
open Filter
variable {O M : Type*} [CommRing O] [Field M] [Algebra O M]
set_option maxHeartbeats 900000
theorem transport_integral_homogeneous (R : Subalgebra O M) (x y a : M)
    (ha : a ∈ R) (hx : a*x ∈ R) (hy : a*y ∈ R)
    (z : M) (hz : z ∈ Algebra.adjoin O ({x,y} : Set M)) :
    ∀ᶠ n : ℕ in atTop, a^n*z ∈ R := by
  have aux : ∃ n : ℕ, a^n*z ∈ R := by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · intro t ht
      rcases Set.mem_insert_iff.mp ht with rfl|h
      · exact ⟨1,by rw [pow_one]; exact hx⟩
      obtain rfl := Set.mem_singleton_iff.mp h
      exact ⟨1,by rw [pow_one]; exact hy⟩
    · intro c
      exact ⟨0,by rw [pow_zero,one_mul]; exact R.algebraMap_mem c⟩
    · rintro u v _ _ ⟨i,hi⟩ ⟨j,hj⟩
      refine ⟨i+j,?_⟩
      rw [mul_add,pow_add,mul_assoc (a^i) (a^j) v, mul_comm (a^i) (a^j),mul_assoc]
      exact R.add_mem (R.mul_mem (R.pow_mem ha j) hi) (R.mul_mem (R.pow_mem ha i) hj)
    · rintro u v _ _ ⟨i,hi⟩ ⟨j,hj⟩
      refine ⟨i+j,?_⟩
      rw [pow_add,mul_mul_mul_comm]
      exact R.mul_mem hi hj
  obtain ⟨i,hi⟩ := aux
  filter_upwards [eventually_ge_atTop i] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm,pow_add,mul_assoc]
  exact R.mul_mem (R.pow_mem ha j) hi

theorem transport_integral_dehomogenize (x y : M) (hy : y ≠ 0)
    (b : M) (hb : b ∈ Algebra.adjoin O ({x/y,y⁻¹} : Set M)) :
    ∀ᶠ n : ℕ in atTop, y^n*b ∈ Algebra.adjoin O ({x,y} : Set M) := by
  refine transport_integral_homogeneous _ _ _ _ ?_ ?_ ?_ b hb
  · exact Algebra.subset_adjoin (by simp)
  · rw [mul_div_cancel₀ _ hy]
    exact Algebra.subset_adjoin (by simp)
  · rw [mul_inv_cancel₀ hy]
    exact Subalgebra.one_mem _

#print axioms transport_integral_dehomogenize
theorem transport_integral_opens (x y : M) (hy : y ≠ 0)
    (v e₀ : M) (hv : v ∈ Algebra.adjoin O ({x/y,y⁻¹} : Set M))
    (he₀ : e₀ ∈ Algebra.adjoin O ({x,y} : Set M)) :
    let R := Algebra.adjoin O ({x,y} : Set M)
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set M)
    ∀ᶠ n : ℕ in atTop,
      let e := y^n * (1 + v*y⁻¹) + e₀
      e ∈ R ∧ ∃ b : S, (b:M) = e^3 * (y⁻¹)^(n*3) ∧
        IsCoprime (⟨y⁻¹,Algebra.subset_adjoin (by simp)⟩ : S) b := by
  intro R S
  have hz : y⁻¹ ∈ S := Algebra.subset_adjoin (by simp)
  have h : ∀ᶠ n : ℕ in atTop, (y⁻¹)^n*e₀ ∈ S :=
    transport_integral_homogeneous S x y y⁻¹ hz
      (by rw [mul_comm,← div_eq_mul_inv]; exact Algebra.subset_adjoin (by simp))
      (by rw [inv_mul_cancel₀ hy]; exact S.one_mem) _ he₀
  have hb : 1 + v*y⁻¹ ∈ S := S.add_mem S.one_mem (S.mul_mem hv hz)
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [transport_integral_dehomogenize x y hy _ hb,eventually_ge_atTop (N+1)] with n hn hn'
  intro e
  have hw : (y⁻¹)^(n-1)*e₀ ∈ S := hN (n-1) (by omega)
  let w : S := ⟨v + (y⁻¹)^(n-1)*e₀,S.add_mem hv hw⟩
  let z : S := ⟨y⁻¹,hz⟩
  refine ⟨R.add_mem hn he₀, (1+w*z)^3, ?_, ?_⟩
  · have he : ((1+w*z:S):M) = e * (y⁻¹)^n := by
      change 1 + (v + (y⁻¹)^(n-1)*e₀)*y⁻¹ = (y^n*(1+v*y⁻¹)+e₀)*(y⁻¹)^n
      have t : y^n*(y⁻¹)^n = 1 := by rw [← mul_pow,mul_inv_cancel₀ hy,one_pow]
      have s : (y⁻¹)^(n-1)*y⁻¹ = (y⁻¹)^n := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
      linear_combination e₀*s - (1+v*y⁻¹)*t
    rw [Subalgebra.coe_pow,he,mul_pow,pow_mul]
  · have hcp : IsCoprime z (1+w*z) := ⟨-w,1,by ring⟩
    exact hcp.pow_right

#print axioms transport_integral_opens
end Q484.Crystal
