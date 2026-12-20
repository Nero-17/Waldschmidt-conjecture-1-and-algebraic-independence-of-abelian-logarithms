import Q484.CrystalFull.TransportIntegralOpensEventual
import Q484.CrystalFull.TransportIntegralOpensMatch
import Q484.CrystalFull.TransportResidueAvoidPair
namespace Q484.Crystal
open Filter
set_option maxHeartbeats 4200000
set_option maxRecDepth 7000
theorem transport_integral_opens_double (O : Type*) [CommRing O] [IsLocalRing O]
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
    (u w : M) (u₂ w₂ : M₂) :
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
    ∀ (d e₀ : R) (v : S), d + Y*e₀ = 1 → f d ≠ 0 →
    (1+v.val*y⁻¹)*u ∈ S → (1+v.val*y⁻¹)*w ∈ S → e₀.val*u ∈ R → e₀.val*w ∈ R →
    ∀ (f₂ : R₂ →+* Algebra.adjoin k ({X',Y'} : Set K))
      (g₂ : S₂ →+* Algebra.adjoin k ({X'/Y',Y'⁻¹} : Set K)),
    Function.Surjective f₂ → RingHom.ker f₂ ≤ Ideal.map (algebraMap O₂ R₂) (IsLocalRing.maximalIdeal O₂) →
    (f₂ Y₂ : K) = Y' → (g₂ z₂ : K) = Y'⁻¹ → Function.Surjective g₂ →
    (∀ (n : ℕ) (a : R₂) (b₂ : S₂), (a:M₂) = y₂^n*(b₂:M₂) → (f₂ a : K) = Y'^n*(g₂ b₂ : K)) →
    ∀ (d₂ e₁ : R₂) (v₂ : S₂), f e₀ = f₂ e₁ → f d = f₂ d₂ →
    (1+v₂.val*y₂⁻¹)*u₂ ∈ S₂ → (1+v₂.val*y₂⁻¹)*w₂ ∈ S₂ → e₁.val*u₂ ∈ R₂ → e₁.val*w₂ ∈ R₂ →
    ∃ (b : S) (e : R) (b₂ : S₂) (e₂ : R₂) (h : ℕ),
      g b = g₂ b₂ ∧ f e = f₂ e₂ ∧ IsCoprime z b ∧ IsCoprime (Y*e) d ∧
      b.val = e.val^3 * z.val^h ∧ b.val*u ∈ S ∧ b.val*w ∈ S ∧ e.val*u ∈ R ∧ e.val*w ∈ R ∧
      IsCoprime z₂ b₂ ∧ IsCoprime (Y₂*e₂) d₂ ∧
      b₂.val = e₂.val^3 * z₂.val^h ∧ b₂.val*u₂ ∈ S₂ ∧ b₂.val*w₂ ∈ S₂ ∧ e₂.val*u₂ ∈ R₂ ∧ e₂.val*w₂ ∈ R₂ := by
  intro R S Y z R₂ S₂ Y₂ z₂ f g sur ker fy gz gs compat d e₀ v he nd hu hw eu ew
  intro f₂ g₂ sur₂ ker₂ fy₂ gz₂ gs₂ compat₂ d₂ e₁ v₂ heq hdq hu₂ hw₂ eu₂ ew₂
  obtain ⟨v',r,v₂',r₂,hr,hr₂,hv,ha⟩ := transport_residue_avoid_pair W F X' Y' ox oy eq R S Y z rfl
    f g fy gz gs compat d e₀ he nd v z₂ g₂ (Subtype.ext (gz.trans gz₂.symm)) gs₂ v₂
  have H := transport_integral_opens_eventual O x y hy a₁ a₂ a₃ a₄ a₆ hx3 u w f sur ker d e₀ v hu hw eu ew v' r hr
  have H₂ := transport_integral_opens_eventual O₂ x₂ y₂ hy₂ c₁ c₂ c₃ c₄ c₆ hx4 u₂ w₂ f₂ sur₂ ker₂ d₂ e₁ v₂ hu₂ hw₂ eu₂ ew₂ v₂' r₂ hr₂
  obtain ⟨n,h₁,h₂,hn⟩ := (H.and (H₂.and ha)).exists
  obtain ⟨b,e,ee,cb,ce,hb,bu,bw,ue,we⟩ := h₁
  obtain ⟨b₂,e₂,ee₂,cb₂,ce₂,hb₂,bu₂,bw₂,ue₂,we₂⟩ := h₂
  have ny : Y' ≠ 0 := by intro h; rw [h,map_zero,HahnSeries.order_zero] at oy; omega
  obtain ⟨ef,bg⟩ := transport_integral_opens_match R S _ _ Y z hy rfl Y' ny f g gz compat v' e₀ e b n ee hb
  obtain ⟨ef₂,bg₂⟩ := transport_integral_opens_match R₂ S₂ _ _ Y₂ z₂ hy₂ rfl Y' ny f₂ g₂ gz₂ compat₂ v₂' e₁ e₂ b₂ n ee₂ hb₂
  have ev : f e = f₂ e₂ := Subtype.ext (by rw [ef,ef₂,hv,heq])
  have bv : g b = g₂ b₂ := Subtype.ext (by rw [bg,bg₂,ev])
  have cp := hn e ee
  refine ⟨b,e,b₂,e₂,n*3,bv,ev,cb,ce cp,hb,bu,bw,ue,we,cb₂,ce₂ ?_,hb₂,bu₂,bw₂,ue₂,we₂⟩
  have yy : f Y = f₂ Y₂ := Subtype.ext (fy.trans fy₂.symm)
  rw [map_mul,yy,ev,hdq] at cp
  rw [map_mul]
  exact cp
#print axioms transport_integral_opens_double
end Q484.Crystal
