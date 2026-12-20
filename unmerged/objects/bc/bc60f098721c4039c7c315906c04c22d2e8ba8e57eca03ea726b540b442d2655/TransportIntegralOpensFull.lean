import Q484.CrystalFull.TransportIntegralOpensCombine
import Q484.CrystalFull.TransportResidueAvoidLift
namespace Q484.Crystal
open Filter
set_option maxHeartbeats 2400000

theorem transport_integral_opens_full (O : Type*) [CommRing O] [IsLocalRing O]
    {M : Type*} [Field M] [Algebra O M]
    {k K : Type*} [Field k] [Field K] [Algebra k K]
    (W : WeierstrassCurve k)
    (F : K →ₐ[k] LaurentSeries k) (X' Y' : K) (ox : (F X').order = -2) (oy : (F Y').order = -3)
    (eq : Y'^2 + algebraMap k K W.a₁*X'*Y' + algebraMap k K W.a₃*Y' =
      X'^3 + algebraMap k K W.a₂*X'^2 + algebraMap k K W.a₄*X' + algebraMap k K W.a₆)
    (x y : M) (hy : y ≠ 0) (a₁ a₂ a₃ a₄ a₆ : O)
    (hx3 : x ^ 3 = y ^ 2 + algebraMap O M a₁ * x * y + algebraMap O M a₃ * y -
      algebraMap O M a₂ * x ^ 2 - algebraMap O M a₄ * x - algebraMap O M a₆)
    (u w : M) :
    let R := Algebra.adjoin O ({x,y} : Set M)
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set M)
    let Y : R := ⟨y,Algebra.subset_adjoin (by simp)⟩
    let z : S := ⟨y⁻¹,Algebra.subset_adjoin (by simp)⟩
    ∀ (f : R →+* Algebra.adjoin k ({X',Y'} : Set K))
      (g : S →+* Algebra.adjoin k ({X'/Y',Y'⁻¹} : Set K)),
    Function.Surjective f → RingHom.ker f ≤ Ideal.map (algebraMap O R) (IsLocalRing.maximalIdeal O) →
    (f Y : K) = Y' → (g z : K) = Y'⁻¹ → Function.Surjective g →
    (∀ (n : ℕ) (a : R) (b : S), (a:M) = y^n*(b:M) → (f a : K) = Y'^n*(g b : K)) →
    ∀ (d e₀ : R) (v : S), d + Y*e₀ = 1 → f d ≠ 0 →
    (1+v.val*y⁻¹)*u ∈ S → (1+v.val*y⁻¹)*w ∈ S → e₀.val*u ∈ R → e₀.val*w ∈ R →
    ∃ (b : S) (e : R) (h : ℕ), IsCoprime z b ∧ IsCoprime (Y*e) d ∧
      b.val = e.val^3 * z.val^h ∧ b.val*u ∈ S ∧ b.val*w ∈ S ∧ e.val*u ∈ R ∧ e.val*w ∈ R := by
  intro R S Y z f g sur ker fy gz gs compat d e₀ v he nd hu hw eu ew
  exact transport_integral_opens_combine O x y hy a₁ a₂ a₃ a₄ a₆ hx3 u w f sur ker d e₀ v hu hw eu ew
    (transport_residue_avoid_lift W F X' Y' ox oy eq R S Y z rfl f g fy gz gs compat d e₀ he nd v)
#print axioms transport_integral_opens_full
end Q484.Crystal
