import Q484.CrystalFull.TransportResidueAvoidLift
namespace Q484.Crystal
open Filter
variable {k K O M : Type*} [Field k] [Field K] [Algebra k K]
  [CommRing O] [Field M] [Algebra O M]
set_option maxHeartbeats 2000000

theorem transport_residue_avoid_pair (W : WeierstrassCurve k)
    (F : K →ₐ[k] LaurentSeries k) (x y : K) (ox : (F x).order = -2) (oy : (F y).order = -3)
    (eq : y^2 + algebraMap k K W.a₁*x*y + algebraMap k K W.a₃*y =
      x^3 + algebraMap k K W.a₂*x^2 + algebraMap k K W.a₄*x + algebraMap k K W.a₆)
    (R S : Subalgebra O M) (Y : R) (z : S) (hz : (z:M) = (Y:M)⁻¹)
    (f : R →+* Algebra.adjoin k ({x,y} : Set K))
    (g : S →+* Algebra.adjoin k ({x/y,y⁻¹} : Set K))
    (fy : (f Y : K) = y) (gz : (g z : K) = y⁻¹) (gs : Function.Surjective g)
    (compat : ∀ (n : ℕ) (a : R) (b : S), (a:M) = (Y:M)^n*(b:M) →
      (f a : K) = y^n*(g b : K))
    (d e₀ : R) (he : d + Y*e₀ = 1) (nd : f d ≠ 0) (v : S)
    {S₂ : Type*} [CommRing S₂] (z₂ : S₂)
    (g₂ : S₂ →+* Algebra.adjoin k ({x/y,y⁻¹} : Set K))
    (gz₂ : g z = g₂ z₂) (gs₂ : Function.Surjective g₂) (v₂ : S₂) :
    ∃ (v' r : S) (v₂' r₂ : S₂), 1 + v'*z = (1+v*z)*r ∧
      1 + v₂'*z₂ = (1+v₂*z₂)*r₂ ∧ g v' = g₂ v₂' ∧
      ∀ᶠ n : ℕ in atTop, ∀ e : R, (e:M) = (Y:M)^n*(1+(v':M)*(Y:M)⁻¹)+(e₀:M) →
        IsCoprime (f (Y*e)) (f d) := by
  obtain ⟨u,hu⟩ := gs (g₂ v₂)
  obtain ⟨v',r,hr,h⟩ := transport_residue_avoid_lift W F x y ox oy eq R S Y z hz f g
    fy gz gs compat d e₀ he nd (v+u+v*u*z)
  let t := (1+v*z)*r
  have ht : 1 + v'*z = (1+u*z)*t := by rw [hr]; unfold t; ring
  have ht' : t = 1+(v'-u*t)*z := by linear_combination -ht
  obtain ⟨a,ha⟩ := gs₂ (g (v'-u*t))
  refine ⟨v',(1+u*z)*r,v₂+a+v₂*a*z₂,1+a*z₂,?_,by ring,?_,h⟩
  · rw [hr]; ring
  have nz : g z ≠ 0 := by
    have ny : y ≠ 0 := by intro e; rw [e,map_zero,HahnSeries.order_zero] at oy; omega
    intro e
    exact inv_ne_zero ny (gz.symm.trans (congrArg Subtype.val e))
  apply mul_right_cancel₀ nz
  apply add_left_cancel (a := 1)
  have hh := congrArg g ht
  rw [map_add,map_one,map_mul,map_mul,map_add,map_one,map_mul,hu] at hh
  rw [hh,ht',map_add,map_one,map_mul,← ha,gz₂]
  simp only [map_add,map_mul]
  ring

#print axioms transport_residue_avoid_pair
end Q484.Crystal
