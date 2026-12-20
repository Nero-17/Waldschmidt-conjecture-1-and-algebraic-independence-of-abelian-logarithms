import Q484.CrystalFull.TransportIntegralOpens
import Q484.CrystalFull.TransportGraphCoprime

namespace Q484.Crystal
open Filter
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 1800000

theorem transport_residue_avoid (W : WeierstrassCurve k)
    (f : K →ₐ[k] LaurentSeries k) (x y : K) (ox : (f x).order = -2) (oy : (f y).order = -3)
    (eq : y^2 + algebraMap k K W.a₁*x*y + algebraMap k K W.a₃*y =
      x^3 + algebraMap k K W.a₂*x^2 + algebraMap k K W.a₄*x + algebraMap k K W.a₆)
    (d : K) (hd : d ∈ Algebra.adjoin k ({x,y} : Set K)) (nd : d ≠ 0) :
    let R := Algebra.adjoin k ({x,y} : Set K)
    let S := Algebra.adjoin k ({x/y,y⁻¹} : Set K)
    let z : S := ⟨y⁻¹,Algebra.subset_adjoin (by simp)⟩
    ∀ b : S, IsCoprime z b → ∃ w v : S, 1 + v*z = b*w ∧
      ∀ᶠ n : ℕ in atTop, ∃ a : R, y^n * (1 + (v:K)*y⁻¹) = d*(a:K) := by
  intro R S z b cb
  have clear := transport_shift_infinity W f x y ox oy eq d hd nd 0
  simp only [map_zero,sub_zero] at clear
  obtain ⟨m,hj,_,hn,_⟩ := clear
  have co := transport_graph_coprime W f x y ox oy eq 0 _ hn
  simp only [map_zero,sub_zero] at co
  let j : S := ⟨d^3/y^m,hj⟩
  have cj : IsCoprime z j := co.2 hj
  obtain ⟨u,r,hr⟩ := cb.mul_right cj
  refine ⟨j*r,-u,by linear_combination -hr,?_⟩
  have id : 1 + (↑(-u) : K)*y⁻¹ = (b:K)*(d^3/y^m*(r:K)) := by
    exact congrArg Subtype.val (show 1 + (-u)*z = b*(j*r) by linear_combination -hr)
  have hy := co.1
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (transport_integral_dehomogenize x y hy _ (S.mul_mem b.property r.property))
  filter_upwards [eventually_ge_atTop (m+N)] with n h
  refine ⟨⟨_,R.mul_mem (R.pow_mem hd 2) (hN (n-m) (by omega))⟩,?_⟩
  change y^n * (1 + (↑(-u) : K)*y⁻¹) = d*(d^2*(y^(n-m)*((b:K)*(r:K))))
  rw [id,show y^n = y^(n-m)*y^m by rw [← pow_add,Nat.sub_add_cancel (by omega : m ≤ n)]]
  field_simp

#print axioms transport_residue_avoid
end Q484.Crystal
