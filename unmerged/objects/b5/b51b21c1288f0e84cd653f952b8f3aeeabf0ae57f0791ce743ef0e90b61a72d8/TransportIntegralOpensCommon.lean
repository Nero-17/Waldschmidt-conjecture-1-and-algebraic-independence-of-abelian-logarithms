import Q484.CrystalFull.TransportIntegralOpensDouble
import Q484.CrystalFull.TransportIntegralOpensNd
import Q484.CrystalFull.TransportOpenFiniteCommon
namespace Q484.Crystal
open Filter
set_option maxHeartbeats 4200000
set_option maxRecDepth 7000
theorem transport_integral_opens_common (O : Type*) [CommRing O] [IsLocalRing O]
    {M : Type*} [Field M] [Algebra O M]
    (O₂ : Type*) [CommRing O₂] [IsLocalRing O₂]
    {M₂ : Type*} [Field M₂] [Algebra O₂ M₂]
    {k K : Type*} [Field k] [Field K] [Algebra k K]
    (W : WeierstrassCurve k)
    (F : K →ₐ[k] LaurentSeries k) (X' Y' : K) (ox : (F X').order = -2) (oy : (F Y').order = -3)
    (eq : Y'^2 + algebraMap k K W.a₁*X'*Y' + algebraMap k K W.a₃*Y' =
      X'^3 + algebraMap k K W.a₂*X'^2 + algebraMap k K W.a₄*X' + algebraMap k K W.a₆)
    (x y : M) (hy : y ≠ 0) (a₁ a₂ a₃ a₄ a₆ : O)
    (hx3 : x ^ 3 = y ^ 2 + algebraMap O M a₁ * x * y + algebraMap O M a₃ * y -
      algebraMap O M a₂ * x ^ 2 - algebraMap O M a₄ * x - algebraMap O M a₆)
    (x₂ y₂ : M₂) (hy₂ : y₂ ≠ 0) (c₁ c₂ c₃ c₄ c₆ : O₂)
    (hx4 : x₂ ^ 3 = y₂ ^ 2 + algebraMap O₂ M₂ c₁ * x₂ * y₂ + algebraMap O₂ M₂ c₃ * y₂ -
      algebraMap O₂ M₂ c₂ * x₂ ^ 2 - algebraMap O₂ M₂ c₄ * x₂ - algebraMap O₂ M₂ c₆)
    (p q : M) (p₂ q₂ : M₂) (nq : q ≠ 0) (nq₂ : q₂ ≠ 0) :
    let R := Algebra.adjoin O ({x,y} : Set M)
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set M)
    let Y : R := ⟨y,Algebra.subset_adjoin (by simp)⟩
    let z : S := ⟨y⁻¹,Algebra.subset_adjoin (by simp)⟩
    let R₂ := Algebra.adjoin O₂ ({x₂,y₂} : Set M₂)
    let S₂ := Algebra.adjoin O₂ ({x₂/y₂,y₂⁻¹} : Set M₂)
    let Y₂ : R₂ := ⟨y₂,Algebra.subset_adjoin (by simp)⟩
    let z₂ : S₂ := ⟨y₂⁻¹,Algebra.subset_adjoin (by simp)⟩
    ∀ (f : R →+* Algebra.adjoin k ({X',Y'} : Set K))
      (g : S →+* Algebra.adjoin k ({X'/Y',Y'⁻¹} : Set K)),
    Function.Surjective f → RingHom.ker f ≤ Ideal.map (algebraMap O R) (IsLocalRing.maximalIdeal O) →
    (f Y : K) = Y' → (g z : K) = Y'⁻¹ → Function.Surjective g →
    (∀ (n : ℕ) (a : R) (b : S), (a:M) = y^n*(b:M) → (f a : K) = Y'^n*(g b : K)) →
    ∀ (f₂ : R₂ →+* Algebra.adjoin k ({X',Y'} : Set K))
      (g₂ : S₂ →+* Algebra.adjoin k ({X'/Y',Y'⁻¹} : Set K)),
    Function.Surjective f₂ → RingHom.ker f₂ ≤ Ideal.map (algebraMap O₂ R₂) (IsLocalRing.maximalIdeal O₂) →
    (f₂ Y₂ : K) = Y' → (g₂ z₂ : K) = Y'⁻¹ → Function.Surjective g₂ →
    (∀ (n : ℕ) (a : R₂) (b₂ : S₂), (a:M₂) = y₂^n*(b₂:M₂) → (f₂ a : K) = Y'^n*(g₂ b₂ : K)) →
    ∀ (d₀ e₀ : R) (v : S), d₀.val + y*e₀.val = 1 → d₀.val*p ∈ R →
    ∀ (hd : d₀.val*q ∈ R), e₀.val*(p/q) ∈ R →
    ∀ (hw : e₀.val*q⁻¹ ∈ R),
    (1+v.val*y⁻¹)*(p/q) ∈ S → (1+v.val*y⁻¹)*q⁻¹ ∈ S →
    ∀ (d₁ e₁ : R₂) (v₂ : S₂), d₁.val + y₂*e₁.val = 1 → d₁.val*p₂ ∈ R₂ →
    ∀ (hd₂ : d₁.val*q₂ ∈ R₂), e₁.val*(p₂/q₂) ∈ R₂ →
    ∀ (hw₂ : e₁.val*q₂⁻¹ ∈ R₂),
    (1+v₂.val*y₂⁻¹)*(p₂/q₂) ∈ S₂ → (1+v₂.val*y₂⁻¹)*q₂⁻¹ ∈ S₂ →
    f ⟨_,hw⟩ * f₂ ⟨_,hd₂⟩ = f e₀ * f₂ d₁ →
    f₂ ⟨_,hw₂⟩ * f ⟨_,hd⟩ = f₂ e₁ * f d₀ →
    ∃ (d : R) (d₂ : R₂), f d = f₂ d₂ ∧ f d ≠ 0 ∧
      d.val*p ∈ R ∧ d.val*q ∈ R ∧ d₂.val*p₂ ∈ R₂ ∧ d₂.val*q₂ ∈ R₂ ∧
    ∃ (b : S) (e : R) (b₂ : S₂) (e₂ : R₂) (h : ℕ),
      g b = g₂ b₂ ∧ f e = f₂ e₂ ∧ IsCoprime z b ∧ IsCoprime (Y*e) d ∧
      b.val = e.val^3 * z.val^h ∧ b.val*(p/q) ∈ S ∧ b.val*q⁻¹ ∈ S ∧ e.val*(p/q) ∈ R ∧ e.val*q⁻¹ ∈ R ∧
      IsCoprime z₂ b₂ ∧ IsCoprime (Y₂*e₂) d₂ ∧
      b₂.val = e₂.val^3 * z₂.val^h ∧ b₂.val*(p₂/q₂) ∈ S₂ ∧ b₂.val*q₂⁻¹ ∈ S₂ ∧ e₂.val*(p₂/q₂) ∈ R₂ ∧ e₂.val*q₂⁻¹ ∈ R₂ := by
  intro R S Y z R₂ S₂ Y₂ z₂ f g sur ker fy gz gs compat f₂ g₂ sur₂ ker₂ fy₂ gz₂ gs₂ compat₂
  intro d₀ e₀ v he dx dy eu ew vu vw d₁ e₁ v₂ he₂ dx₂ dy₂ eu₂ ew₂ vu₂ vw₂ cross cross₂
  have hyf : f Y = f₂ Y₂ := Subtype.ext (fy.trans fy₂.symm)
  obtain ⟨d,a,d₂,eNew,ha,dp,dq,au,aw,_,dp₂,dq₂,au₂,aw₂,hd,ea⟩ :=
    transport_open_match R Y p q f sur R₂ Y₂ p₂ q₂ f₂ sur₂ nq nq₂ hyf
      d₀ e₀ (Subtype.ext he) dx dy eu ew d₁ e₁ (Subtype.ext he₂) dx₂ dy₂ eu₂ ew₂ cross cross₂
  have nd := transport_integral_opens_nd W F X' Y' ox oy eq f Y d a fy ha
  refine ⟨d,d₂,hd,nd,dp,dq,dp₂,dq₂,?_⟩
  exact transport_integral_opens_double O O₂ W F X' Y' ox oy eq x y hy a₁ a₂ a₃ a₄ a₆ hx3
    x₂ y₂ hy₂ c₁ c₂ c₃ c₄ c₆ hx4 (p/q) q⁻¹ (p₂/q₂) q₂⁻¹
    f g sur ker fy gz gs compat d a v ha nd vu vw au aw
    f₂ g₂ sur₂ ker₂ fy₂ gz₂ gs₂ compat₂ d₂ eNew v₂ ea hd vu₂ vw₂ au₂ aw₂
#print axioms transport_integral_opens_common
end Q484.Crystal
