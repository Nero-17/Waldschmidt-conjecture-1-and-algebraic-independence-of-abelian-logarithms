import Q484.CrystalFull.TransportTorsorJointSpecial27
import Q484.CrystalFull.TransportTorsorJointSurj27
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull MvPolynomial
universe u
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
theorem firstJointMapped27 (O : Type u) [CommRing O] [IsLocalRing O]
    {M : Type u} [Field M] [Algebra O M]
    (O₂ : Type u) [CommRing O₂] [IsLocalRing O₂]
    {M₂ : Type u} [Field M₂] [Algebra O₂ M₂]
    {κ K : Type u} [Field κ] [Field K] [Algebra κ K]
    (W₀ : WeierstrassCurve κ)
    (atlas : K →ₐ[κ] LaurentSeries κ) (X' Y' : K) (ox : (atlas X').order = -2) (oy : (atlas Y').order = -3)
    (eq : Y'^2 + algebraMap κ K W₀.a₁*X'*Y' + algebraMap κ K W₀.a₃*Y' =
      X'^3 + algebraMap κ K W₀.a₂*X'^2 + algebraMap κ K W₀.a₄*X' + algebraMap κ K W₀.a₆)
    (x y : M) (hy : y ≠ 0) (a₁ aTwo a₃ a₄ a₆ : O)
    (hx3 : x ^ 3 = y ^ 2 + algebraMap O M a₁ * x * y + algebraMap O M a₃ * y -
      algebraMap O M aTwo * x ^ 2 - algebraMap O M a₄ * x - algebraMap O M a₆)
    (x₂ y₂ : M₂) (hy₂ : y₂ ≠ 0) (c₁ cTwo c₃ c₄ c₆ : O₂)
    (hx4 : x₂ ^ 3 = y₂ ^ 2 + algebraMap O₂ M₂ c₁ * x₂ * y₂ + algebraMap O₂ M₂ c₃ * y₂ -
      algebraMap O₂ M₂ cTwo * x₂ ^ 2 - algebraMap O₂ M₂ c₄ * x₂ - algebraMap O₂ M₂ c₆)
    (p₁ q : M) (p₂ q₂ : M₂) (nq : q ≠ 0) (nq₂ : q₂ ≠ 0) :
    let R := Algebra.adjoin O ({x,y} : Set M)
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set M)
    let Y : R := ⟨y,Algebra.subset_adjoin (by simp)⟩
    let z : S := ⟨y⁻¹,Algebra.subset_adjoin (by simp)⟩
    let R₂ := Algebra.adjoin O₂ ({x₂,y₂} : Set M₂)
    let S₂ := Algebra.adjoin O₂ ({x₂/y₂,y₂⁻¹} : Set M₂)
    let Y₂ : R₂ := ⟨y₂,Algebra.subset_adjoin (by simp)⟩
    let z₂ : S₂ := ⟨y₂⁻¹,Algebra.subset_adjoin (by simp)⟩
    ∀ (f : R →+* Algebra.adjoin κ ({X',Y'} : Set K))
      (g : S →+* Algebra.adjoin κ ({X'/Y',Y'⁻¹} : Set K)),
    Function.Surjective f → RingHom.ker f ≤ Ideal.map (algebraMap O R) (IsLocalRing.maximalIdeal O) →
    (f Y : K) = Y' → (g z : K) = Y'⁻¹ → Function.Surjective g →
    (∀ (n : ℕ) (num : R) (den : S), (num:M) = y^n*(den:M) → (f num : K) = Y'^n*(g den : K)) →
    ∀ (f₂ : R₂ →+* Algebra.adjoin κ ({X',Y'} : Set K))
      (g₂ : S₂ →+* Algebra.adjoin κ ({X'/Y',Y'⁻¹} : Set K)),
    Function.Surjective f₂ → RingHom.ker f₂ ≤ Ideal.map (algebraMap O₂ R₂) (IsLocalRing.maximalIdeal O₂) →
    (f₂ Y₂ : K) = Y' → (g₂ z₂ : K) = Y'⁻¹ → Function.Surjective g₂ →
    (∀ (n : ℕ) (num : R₂) (den₂ : S₂), (num:M₂) = y₂^n*(den₂:M₂) → (f₂ num : K) = Y'^n*(g₂ den₂ : K)) →
    let inc := (Algebra.adjoin κ ({X',Y'} : Set K)).val.toRingHom
    ∀ (num den : R) (num₂ den₂ : R₂), den.val*q = num.val → den₂.val*q₂ = num₂.val →
    inc (f den) ≠ 0 → inc (f₂ den₂) ≠ 0 → f num * f₂ den₂ = f₂ num₂ * f den →
    (∃ d e : R, d.val+y*e.val = 1 ∧ d.val*p₁ ∈ R ∧ d.val*q ∈ R ∧
      e.val*(p₁/q) ∈ R ∧ e.val*q⁻¹ ∈ R) →
    (∃ v : S, (1+v.val*y⁻¹)*(p₁/q) ∈ S ∧ (1+v.val*y⁻¹)*q⁻¹ ∈ S) →
    (∃ d e : R₂, d.val+y₂*e.val = 1 ∧ d.val*p₂ ∈ R₂ ∧ d.val*q₂ ∈ R₂ ∧
      e.val*(p₂/q₂) ∈ R₂ ∧ e.val*q₂⁻¹ ∈ R₂) →
    (∃ v : S₂, (1+v.val*y₂⁻¹)*(p₂/q₂) ∈ S₂ ∧ (1+v.val*y₂⁻¹)*q₂⁻¹ ∈ S₂) →
    ∀ [Algebra O κ] [Algebra O₂ κ]
    (Y₀ : WeierstrassCurve.Affine κ)
    (i : Y₀.CoordinateRing →ₐ[κ] K) (j : pdInfinityRing Y₀ →ₐ[κ] K)
    (hi : Function.Injective i) (hj : Function.Injective j)

    (W : WeierstrassCurve.Affine O) (eq : W.map (algebraMap O κ) = Y₀)
    (i₀ : W.CoordinateRing →ₐ[O] M) (j₀ : pdInfinityRing W →ₐ[O] M)
    (ix : i₀ (traceFrobX W) = x) (iy : i₀ (traceFrobY W) = y)
    (jt : j₀ (traceFrobT W) = x/y) (jz : j₀ (traceFrobZ W) = y⁻¹)
    (hc : ∀ x, (f (algebraMap O R x) : K) = algebraMap κ K (algebraMap O κ x))
    (hcI : ∀ x, (g (algebraMap O S x) : K) = algebraMap κ K (algebraMap O κ x))
    (hx : (f (⟨x,Algebra.subset_adjoin (by simp)⟩ : R) : K) = i (traceFrobX Y₀))
    (hyW : (f (⟨y,Algebra.subset_adjoin (by simp)⟩ : R) : K) = i (traceFrobY Y₀))
    (ht : (g (⟨x/y,Algebra.subset_adjoin (by simp)⟩ : S) : K) = j (traceFrobT Y₀))
    (hz : (g (⟨y⁻¹,Algebra.subset_adjoin (by simp)⟩ : S) : K) = j (traceFrobZ Y₀))

    (W₂ : WeierstrassCurve.Affine O₂) (eq₂ : W₂.map (algebraMap O₂ κ) = Y₀)
    (i₂ : W₂.CoordinateRing →ₐ[O₂] M₂) (j₂ : pdInfinityRing W₂ →ₐ[O₂] M₂)
    (ix₂ : i₂ (traceFrobX W₂) = x₂) (iy₂ : i₂ (traceFrobY W₂) = y₂)
    (jt₂ : j₂ (traceFrobT W₂) = x₂/y₂) (jz₂ : j₂ (traceFrobZ W₂) = y₂⁻¹)
    (hc₂ : ∀ x, (f₂ (algebraMap O₂ R₂ x) : K) = algebraMap κ K (algebraMap O₂ κ x))
    (hcI₂ : ∀ x, (g₂ (algebraMap O₂ S₂ x) : K) = algebraMap κ K (algebraMap O₂ κ x))
    (hx₂ : (f₂ (⟨x₂,Algebra.subset_adjoin (by simp)⟩ : R₂) : K) = i (traceFrobX Y₀))
    (hyW₂ : (f₂ (⟨y₂,Algebra.subset_adjoin (by simp)⟩ : R₂) : K) = i (traceFrobY Y₀))
    (ht₂ : (g₂ (⟨x₂/y₂,Algebra.subset_adjoin (by simp)⟩ : S₂) : K) = j (traceFrobT Y₀))
    (hz₂ : (g₂ (⟨y₂⁻¹,Algebra.subset_adjoin (by simp)⟩ : S₂) : K) = j (traceFrobZ Y₀))

    [Y₀.IsElliptic] {F : Type u} [Field F] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    [Algebra.IsAlgebraic (ZMod p) F] (ρ : O →+* F) (sur : Function.Surjective ρ)
    (ι : F →+* κ) (hρ : algebraMap O κ = ι.comp ρ) (s : Finset O) (ζ : F),
    ∃ (dR : R) (dR₂ : R₂) (bR : S) (eR : R) (bR₂ : S₂) (eR₂ : R₂) (n : ℕ),
      TransportReferenceIntegral O x y p₁ q dR.val eR.val bR.val n ∧
      TransportReferenceIntegral O₂ x₂ y₂ p₂ q₂ dR₂.val eR₂.val bR₂.val n ∧
    ∃ (b : pdInfinityRing W) (e d : W.CoordinateRing)
      (b₂ : pdInfinityRing W₂) (e₂ d₂ : W₂.CoordinateRing),
      j₀ b = bR.val ∧ i₀ e = eR.val ∧ i₀ d = dR.val ∧ j₂ b₂ = bR₂.val ∧ i₂ e₂ = eR₂.val ∧ i₂ d₂ = dR₂.val ∧
    ∃ k : Subfield κ, Finite k ∧ Function.Surjective (transportPreimageMap (ι.comp ρ) k) ∧
      (∀ x ∈ s, x ∈ transportPreimage (ι.comp ρ) k) ∧ ι ζ ∈ k ∧
      ∃ (Y : WeierstrassCurve.Affine k), Y.IsElliptic ∧
      W.map (algebraMap O κ) = Y.map (algebraMap k κ) ∧
      W₂.map (algebraMap O₂ κ) = Y.map (algebraMap k κ) ∧
    ∃ (B : pdInfinityRing Y) (E D : Y.CoordinateRing),
    ∃ v : Fin 4 → MvPolynomial (Fin 2) k, firstFourEval25 Y B E D v ∧
      firstFourEval25 (W.map (algebraMap O κ)) ((traceCurveExtension W κ).infinity b)
        ((traceCurveExtension W κ).affine e) ((traceCurveExtension W κ).affine d)
        (fun i => map (algebraMap k κ) (v i)) ∧
      firstFourEval25 (W₂.map (algebraMap O₂ κ)) ((traceCurveExtension W₂ κ).infinity b₂)
        ((traceCurveExtension W₂ κ).affine e₂) ((traceCurveExtension W₂ κ).affine d₂)
        (fun i => map (algebraMap k κ) (v i)) := by
  intro R S Y z R₂ S₂ Y₂ z₂ f g sf ker fy gz gs compat f₂ g₂ sf₂ ker₂ fy₂ gz₂ gs₂ compat₂
  intro inc num den num₂ den₂ eq₁ eq₂ nz nz₂ same ha hb ha₂ hb₂
  intro _ _ Y₀ i j hi hj W eqW i₀ j₀ ix iy jt jz hc hcI hx hyW ht hz
  intro W₂ eqW₂ i₂ j₂ ix₂ iy₂ jt₂ jz₂ hc₂ hcI₂ hx₂ hyW₂ ht₂ hz₂
  intro _ F _ p _ _ _ ρ sur ι hρ s ζ
  obtain ⟨a,c,sa,sc,ra,rc⟩ := firstJointSurj27 W x y i₀ j₀ ix iy jt jz
  obtain ⟨a₂,c₂,sa₂,sc₂,ra₂,rc₂⟩ := firstJointSurj27 W₂ x₂ y₂ i₂ j₂ ix₂ iy₂ jt₂ jz₂
  obtain ⟨dR,dR₂,bR,eR,bR₂,eR₂,n,h₁,h₂,b,e,d,b₂,e₂,d₂,cb,ae,ad,cb₂,ae₂,ad₂,out⟩ :=
    firstJointSpecial27 O O₂ W₀ atlas X' Y' ox oy eq x y hy a₁ aTwo a₃ a₄ a₆ hx3
      x₂ y₂ hy₂ c₁ cTwo c₃ c₄ c₆ hx4 p₁ q p₂ q₂ nq nq₂
      f g sf ker fy gz gs compat f₂ g₂ sf₂ ker₂ fy₂ gz₂ gs₂ compat₂
      num den num₂ den₂ eq₁ eq₂ nz nz₂ same ha hb ha₂ hb₂
      Y₀ i j hi hj W eqW a c sa sc hc hcI
      ((congrArg (fun z : R => (f z : K)) (Subtype.ext ((ra (traceFrobX W)).trans ix))).trans hx)
      ((congrArg (fun z : R => (f z : K)) (Subtype.ext ((ra (traceFrobY W)).trans iy))).trans hyW)
      ((congrArg (fun z : S => (g z : K)) (Subtype.ext ((rc (traceFrobT W)).trans jt))).trans ht)
      ((congrArg (fun z : S => (g z : K)) (Subtype.ext ((rc (traceFrobZ W)).trans jz))).trans hz)
      W₂ eqW₂ a₂ c₂ sa₂ sc₂ hc₂ hcI₂
      ((congrArg (fun z : R₂ => (f₂ z : K)) (Subtype.ext ((ra₂ (traceFrobX W₂)).trans ix₂))).trans hx₂)
      ((congrArg (fun z : R₂ => (f₂ z : K)) (Subtype.ext ((ra₂ (traceFrobY W₂)).trans iy₂))).trans hyW₂)
      ((congrArg (fun z : S₂ => (g₂ z : K)) (Subtype.ext ((rc₂ (traceFrobT W₂)).trans jt₂))).trans ht₂)
      ((congrArg (fun z : S₂ => (g₂ z : K)) (Subtype.ext ((rc₂ (traceFrobZ W₂)).trans jz₂))).trans hz₂)
      (p:=p) ρ sur ι hρ s ζ
  refine ⟨dR,dR₂,bR,eR,bR₂,eR₂,n,h₁,h₂,b,e,d,b₂,e₂,d₂,?_,?_,?_,?_,?_,?_,out⟩
  · rw [← rc,cb]
  · rw [← ra,ae]
  · rw [← ra,ad]
  · rw [← rc₂,cb₂]
  · rw [← ra₂,ae₂]
  · rw [← ra₂,ad₂]
#print axioms firstJointMapped27
end Q484.Crystal.NeroFirstCopy

