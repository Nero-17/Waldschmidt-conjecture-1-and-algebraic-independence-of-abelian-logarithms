import Q484.CrystalFull.TransportIntegralOpensGlue
import Q484.CrystalFull.TransportReferenceIntegralPair
import Q484.CrystalFull.TransportIntegralOpensCommon
import Q484.CrystalFull.TransportOpenCross
namespace Q484.Crystal
open Filter Q484.CrystalFull
set_option maxHeartbeats 4200000
set_option maxRecDepth 7000
universe u
theorem transport_reference_integral_glue (O : Type u) [CommRing O] [IsLocalRing O]
    {M : Type*} [Field M] [Algebra O M]
    {M₂ : Type*} [Field M₂] [Algebra O M₂]
    {k K : Type*} [Field k] [Field K] [Algebra k K]
    {L G : Type u} [Field L] [Field G] {ℓ : ℕ} [Fact ℓ.Prime]
    [Algebra (ZMod ℓ) L] [Algebra.IsAlgebraic (ZMod ℓ) L]
    (ρ : O →+* L) (onto : Function.Surjective ρ) (ι : L →+* G) (s : Finset O) (v : Finset L)
    (W : WeierstrassCurve k)
    (F : K →ₐ[k] LaurentSeries k) (X' Y' : K) (ox : (F X').order = -2) (oy : (F Y').order = -3)
    (eq : Y'^2 + algebraMap k K W.a₁*X'*Y' + algebraMap k K W.a₃*Y' =
      X'^3 + algebraMap k K W.a₂*X'^2 + algebraMap k K W.a₄*X' + algebraMap k K W.a₆)
    (x y : M) (hy : y ≠ 0) (a₁ a₂ a₃ a₄ a₆ : O)
    (hx3 : x ^ 3 = y ^ 2 + algebraMap O M a₁ * x * y + algebraMap O M a₃ * y -
      algebraMap O M a₂ * x ^ 2 - algebraMap O M a₄ * x - algebraMap O M a₆)
    (x₂ y₂ : M₂) (hy₂ : y₂ ≠ 0) (c₁ c₂ c₃ c₄ c₆ : O)
    (hx4 : x₂ ^ 3 = y₂ ^ 2 + algebraMap O M₂ c₁ * x₂ * y₂ + algebraMap O M₂ c₃ * y₂ -
      algebraMap O M₂ c₂ * x₂ ^ 2 - algebraMap O M₂ c₄ * x₂ - algebraMap O M₂ c₆)
    (p q : M) (p₂ q₂ : M₂) (nq : q ≠ 0) (nq₂ : q₂ ≠ 0) :
    let R := Algebra.adjoin O ({x,y} : Set M)
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set M)
    let Y : R := ⟨y,Algebra.subset_adjoin (by simp)⟩
    let z : S := ⟨y⁻¹,Algebra.subset_adjoin (by simp)⟩
    let R₂ := Algebra.adjoin O ({x₂,y₂} : Set M₂)
    let S₂ := Algebra.adjoin O ({x₂/y₂,y₂⁻¹} : Set M₂)
    let Y₂ : R₂ := ⟨y₂,Algebra.subset_adjoin (by simp)⟩
    let z₂ : S₂ := ⟨y₂⁻¹,Algebra.subset_adjoin (by simp)⟩
    ∀ (f : R →+* Algebra.adjoin k ({X',Y'} : Set K))
      (g : S →+* Algebra.adjoin k ({X'/Y',Y'⁻¹} : Set K)),
    Function.Surjective f → RingHom.ker f ≤ Ideal.map (algebraMap O R) (IsLocalRing.maximalIdeal O) →
    (f Y : K) = Y' → (g z : K) = Y'⁻¹ → Function.Surjective g →
    (∀ (n : ℕ) (a : R) (b : S), (a:M) = y^n*(b:M) → (f a : K) = Y'^n*(g b : K)) →
    ∀ (f₂ : R₂ →+* Algebra.adjoin k ({X',Y'} : Set K))
      (g₂ : S₂ →+* Algebra.adjoin k ({X'/Y',Y'⁻¹} : Set K)),
    Function.Surjective f₂ → RingHom.ker f₂ ≤ Ideal.map (algebraMap O R₂) (IsLocalRing.maximalIdeal O) →
    (f₂ Y₂ : K) = Y' → (g₂ z₂ : K) = Y'⁻¹ → Function.Surjective g₂ →
    (∀ (n : ℕ) (a : R₂) (b₂ : S₂), (a:M₂) = y₂^n*(b₂:M₂) → (f₂ a : K) = Y'^n*(g₂ b₂ : K)) →
    let j := (Algebra.adjoin k ({X',Y'} : Set K)).val.toRingHom
    ∀ (t : K), TransportAt (j.comp f) q t → TransportAt (j.comp f₂) q₂ t →
    (∃ d e : R, d.val+y*e.val = 1 ∧ d.val*p ∈ R ∧ d.val*q ∈ R ∧
      e.val*(p/q) ∈ R ∧ e.val*q⁻¹ ∈ R) →
    (∃ v : S, (1+v.val*y⁻¹)*(p/q) ∈ S ∧ (1+v.val*y⁻¹)*q⁻¹ ∈ S) →
    (∃ d e : R₂, d.val+y₂*e.val = 1 ∧ d.val*p₂ ∈ R₂ ∧ d.val*q₂ ∈ R₂ ∧
      e.val*(p₂/q₂) ∈ R₂ ∧ e.val*q₂⁻¹ ∈ R₂) →
    (∃ v : S₂, (1+v.val*y₂⁻¹)*(p₂/q₂) ∈ S₂ ∧ (1+v.val*y₂⁻¹)*q₂⁻¹ ∈ S₂) →
    ∃ (d : R) (d₂ : R₂) (b : S) (b₂ : S₂) (e : R) (e₂ : R₂) (m : ℕ),
      f d = f₂ d₂ ∧ f d ≠ 0 ∧ g b = g₂ b₂ ∧ f e = f₂ e₂ ∧
      ∃ l : Subfield G, Finite l ∧ Function.Surjective (transportPreimageMap (ι.comp ρ) l) ∧
      (∀ z ∈ s, z ∈ transportPreimage (ι.comp ρ) l) ∧ (∀ z ∈ v, ι z ∈ l) ∧
      ∀ A : Subring O, transportPreimage (ι.comp ρ) l ≤ A →
      TransportReferenceIntegral A x y p q d.val e.val b.val m ∧
      TransportReferenceIntegral A x₂ y₂ p₂ q₂ d₂.val e₂.val b₂.val m := by
  intro R S Y z R₂ S₂ Y₂ z₂ f g sur ker fy gz gs compat f₂ g₂ sur₂ ker₂ fy₂ gz₂ gs₂ compat₂
  intro j t h h₂ ha hb ha₂ hb₂
  obtain ⟨d,d₂,fd,nd,dp,dq,dp₂,dq₂,b,e,b₂,e₂,m,gb,fe,cb,ce,be,bu,bw,eu,ew,
    cb₂,ce₂,be₂,bu₂,bw₂,eu₂,ew₂⟩ :=
    transport_integral_opens_glue O O W F X' Y' ox oy eq x y hy a₁ a₂ a₃ a₄ a₆ hx3
      x₂ y₂ hy₂ c₁ c₂ c₃ c₄ c₆ hx4 p q p₂ q₂ nq nq₂
      f g sur ker fy gz gs compat f₂ g₂ sur₂ ker₂ fy₂ gz₂ gs₂ compat₂ t h h₂ ha hb ha₂ hb₂
  refine ⟨d,d₂,b,b₂,e,e₂,m,fd,nd,gb,fe,?_⟩
  exact transport_reference_integral_pair (p:=ℓ) ρ onto ι s v
    (transport_reference_integral_make O x y p q m d b e dp dq cb ce be bu bw eu ew)
    (transport_reference_integral_make O x₂ y₂ p₂ q₂ m d₂ b₂ e₂ dp₂ dq₂ cb₂ ce₂ be₂ bu₂ bw₂ eu₂ ew₂)
#print axioms transport_reference_integral_glue
end Q484.Crystal
