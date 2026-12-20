import Q484.CrystalFull.TransportIntegralOpensCommon
import Q484.CrystalFull.TransportIntegralMapsWith
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
theorem firstDeuringJointOpensN7 (O : Type*) [CommRing O] [IsLocalRing O]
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
      g b = g₂ b₂ ∧ f e = f₂ e₂ ∧ TransportReferenceIntegral O x y p q d.val e.val b.val h ∧
      TransportReferenceIntegral O₂ x₂ y₂ p₂ q₂ d₂.val e₂.val b₂.val h := by
  intro R S Y z R₂ S₂ Y₂ z₂ f g sur ker fy gz gs compat f₂ g₂ sur₂ ker₂ fy₂ gz₂ gs₂ compat₂
  intro d₀ e₀ v he dx dy eu ew vu vw d₁ e₁ v₂ he₂ dx₂ dy₂ eu₂ ew₂ vu₂ vw₂ cross cross₂
  obtain ⟨d,d₂,hd,nd,dp,dq,dp₂,dq₂,b,e,b₂,e₂,h,hb,heq,cb,cd,be,bu,bw,au,aw,cb₂,cd₂,be₂,bu₂,bw₂,au₂,aw₂⟩ :=
    transport_integral_opens_common O O₂ W F X' Y' ox oy eq x y hy a₁ a₂ a₃ a₄ a₆ hx3
      x₂ y₂ hy₂ c₁ c₂ c₃ c₄ c₆ hx4 p q p₂ q₂ nq nq₂
      f g sur ker fy gz gs compat f₂ g₂ sur₂ ker₂ fy₂ gz₂ gs₂ compat₂
      d₀ e₀ v he dx dy eu ew vu vw d₁ e₁ v₂ he₂ dx₂ dy₂ eu₂ ew₂ vu₂ vw₂ cross cross₂
  exact ⟨d,d₂,hd,nd,dp,dq,dp₂,dq₂,b,e,b₂,e₂,h,hb,heq,
    transport_reference_integral_make O x y p q h d b e dp dq cb cd be bu bw au aw,
    transport_reference_integral_make O₂ x₂ y₂ p₂ q₂ h d₂ b₂ e₂ dp₂ dq₂ cb₂ cd₂ be₂ bu₂ bw₂ au₂ aw₂⟩

variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve.Affine R)
local notation "G" => (W.map (algebraMap R K))
local notation "M" => WeierstrassCurve.Affine.FunctionField (W.map (algebraMap R K))
local notation "X₀" => traceGenericX G
local notation "Y₀" => traceGenericY G

theorem firstDeuringDenominatorsN7 (hy : Y₀ ≠ 0)
    {p q d₀ e₀ b₀ : M} {n : ℕ}
    (given : TransportReferenceIntegral R X₀ Y₀ p q d₀ e₀ b₀ n) :
    let A := Algebra.adjoin R ({X₀,Y₀} : Set M)
    let S := Algebra.adjoin R ({X₀/Y₀,Y₀⁻¹} : Set M)
    ∃ (i : W.CoordinateRing →ₐ[R] M) (g : pdInfinityRing W →ₐ[R] M)
      (f : pdAffineIntersection W →ₐ[R] M),
      Function.Injective i ∧ Function.Injective g ∧ Function.Injective f ∧
      (∀ x, f (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = i x) ∧
      (∀ x, f (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x) = g x) ∧
      i (traceFrobX W) = X₀ ∧ i (traceFrobY W) = Y₀ ∧
      g (traceFrobT W) = X₀/Y₀ ∧ g (traceFrobZ W) = Y₀⁻¹ ∧ i.range = A ∧ g.range = S ∧
    ∃ (B : pdInfinityRing W) (E D : W.CoordinateRing),
      g B = b₀ ∧ i E = e₀ ∧ i D = d₀ ∧
      IsCoprime (traceFrobZ W) B ∧ IsCoprime (traceFrobY W * E) D ∧
      traceTransportOverlapMap W B =
        (algebraMap W.CoordinateRing (pdAffineIntersection W) E)^3 *
          traceTransportOverlapMap W (traceFrobZ W)^n  := by
  intro A S
  obtain ⟨_,_,d,e,b,rfl,rfl,rfl,hp,hc,eq,_⟩ := given
  obtain ⟨i,g,f,hi,hg,hf,ia,ib,hx,hy',ht,hz,ri,rg⟩ :=
    transport_integral_full_range (K:=K) W (fun _ => rfl) hy
  refine ⟨i,g,f,hi,hg,hf,ia,ib,hx,hy',ht,hz,ri,rg,?_⟩
  exact transport_integral_opens_pair W i g f hi hg hf ia ib A S ri rg
    ⟨Y₀,Algebra.subset_adjoin (by simp)⟩ e d ⟨Y₀⁻¹,Algebra.subset_adjoin (by simp)⟩ b
    n hy' hz hc hp eq

#print axioms firstDeuringJointOpensN7
#print axioms firstDeuringDenominatorsN7
end Q484.Crystal.NeroFirstCopy
