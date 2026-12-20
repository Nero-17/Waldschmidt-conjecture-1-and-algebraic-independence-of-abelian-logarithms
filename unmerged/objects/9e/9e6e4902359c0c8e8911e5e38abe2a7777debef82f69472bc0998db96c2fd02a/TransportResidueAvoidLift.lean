import Q484.CrystalFull.TransportResidueAvoid
namespace Q484.Crystal
open Filter
variable {k K O M : Type*} [Field k] [Field K] [Algebra k K]
  [CommRing O] [Field M] [Algebra O M]
set_option maxHeartbeats 2000000

theorem transport_residue_avoid_lift (W : WeierstrassCurve k)
    (F : K →ₐ[k] LaurentSeries k) (x y : K) (ox : (F x).order = -2) (oy : (F y).order = -3)
    (eq : y^2 + algebraMap k K W.a₁*x*y + algebraMap k K W.a₃*y =
      x^3 + algebraMap k K W.a₂*x^2 + algebraMap k K W.a₄*x + algebraMap k K W.a₆)
    (R S : Subalgebra O M) (Y : R) (z : S) (hz : (z:M) = (Y:M)⁻¹)
    (f : R →+* Algebra.adjoin k ({x,y} : Set K))
    (g : S →+* Algebra.adjoin k ({x/y,y⁻¹} : Set K))
    (fy : (f Y : K) = y) (gz : (g z : K) = y⁻¹) (gs : Function.Surjective g)
    (compat : ∀ (n : ℕ) (a : R) (b : S), (a:M) = (Y:M)^n*(b:M) →
      (f a : K) = y^n*(g b : K))
    (d e₀ : R) (he : d + Y*e₀ = 1) (nd : f d ≠ 0) (v : S) :
    ∃ v' r : S, 1 + v'*z = (1+v*z)*r ∧
      ∀ᶠ n : ℕ in atTop, ∀ e : R, (e:M) = (Y:M)^n*(1+(v':M)*(Y:M)⁻¹)+(e₀:M) →
        IsCoprime (f (Y*e)) (f d) := by
  clear fy
  have hy : y ≠ 0 := by intro h; rw [h,map_zero,HahnSeries.order_zero] at oy; omega
  have nz : (f d:K) ≠ 0 := fun h => nd (Subtype.ext h)
  obtain ⟨_,w,_,hw⟩ := transport_residue_avoid W F x y ox oy eq _ (f d).property nz 1
    ⟨0,1,by ring⟩
  obtain ⟨u,hu⟩ := gs w
  let v' := v+u+v*u*z
  have hv : 1 + v'*z = (1+v*z)*(1+u*z) := by unfold v'; ring
  refine ⟨v',1+u*z,hv,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (transport_integral_dehomogenize x y hy _ (g (1+v*z)).property)
  obtain ⟨A,hA⟩ := eventually_atTop.1 hw
  filter_upwards [eventually_ge_atTop (N+A)] with n h
  intro e ee
  obtain ⟨a,ha⟩ := hA (n-N) (by omega)

  have hnN := Nat.sub_add_cancel (by omega : N ≤ n)
  have hpow : y^n = y^(n-N)*y^N := by rw [← pow_add,hnN]
  have hem := compat n (e-e₀) (1+v'*z) (by
    simp only [Subalgebra.coe_sub,Subalgebra.coe_add,Subalgebra.coe_mul,Subalgebra.coe_one,hz,ee,add_sub_cancel_right])
  rw [hv,map_mul,map_add g 1 (u*z),map_one,map_mul g u z,hu] at hem

  let b : Algebra.adjoin k ({x,y} : Set K) := ⟨_,hN N le_rfl⟩
  have div : f e - f e₀ = f d * (a*b) := by
    apply Subtype.ext
    rw [← map_sub]
    change (↑(f (e-e₀)) : K) = (f d : K)*((a:K)*(y^N*(g (1+v*z):K)))
    rw [hem,Subalgebra.coe_mul,Subalgebra.coe_add,Subalgebra.coe_one,Subalgebra.coe_mul,gz,← mul_assoc (f d:K) (a:K),← ha,hpow]
    ring
  refine ⟨1,1-f Y*(a*b),?_⟩
  have h1 := congrArg f he
  rw [map_add,map_mul,map_one] at h1
  rw [map_mul]
  linear_combination h1 + f Y * div

#print axioms transport_residue_avoid_lift
end Q484.Crystal


