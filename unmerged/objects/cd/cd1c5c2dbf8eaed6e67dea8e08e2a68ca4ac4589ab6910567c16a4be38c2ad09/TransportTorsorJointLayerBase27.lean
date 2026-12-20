import Q484.CrystalFull.TransportTorsorJointLayer27
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull MvPolynomial
universe u
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
theorem firstJointLayerBase27 (O : Type u) [CommRing O] [IsLocalRing O]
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
    (a : W.CoordinateRing →ₐ[O] R) (c : pdInfinityRing W →ₐ[O] S)
    (sa : Function.Surjective a) (sc : Function.Surjective c)
    (hc : ∀ x, (f (algebraMap O R x) : K) = algebraMap κ K (algebraMap O κ x))
    (hcI : ∀ x, (g (algebraMap O S x) : K) = algebraMap κ K (algebraMap O κ x))
    (hx : (f (a (traceFrobX W)) : K) = i (traceFrobX Y₀))
    (hyW : (f (a (traceFrobY W)) : K) = i (traceFrobY Y₀))
    (ht : (g (c (traceFrobT W)) : K) = j (traceFrobT Y₀))
    (hz : (g (c (traceFrobZ W)) : K) = j (traceFrobZ Y₀))

    (W₂ : WeierstrassCurve.Affine O₂) (eq₂ : W₂.map (algebraMap O₂ κ) = Y₀)
    (a₂ : W₂.CoordinateRing →ₐ[O₂] R₂) (c₂ : pdInfinityRing W₂ →ₐ[O₂] S₂)
    (sa₂ : Function.Surjective a₂) (sc₂ : Function.Surjective c₂)
    (hc₂ : ∀ x, (f₂ (algebraMap O₂ R₂ x) : K) = algebraMap κ K (algebraMap O₂ κ x))
    (hcI₂ : ∀ x, (g₂ (algebraMap O₂ S₂ x) : K) = algebraMap κ K (algebraMap O₂ κ x))
    (hx₂ : (f₂ (a₂ (traceFrobX W₂)) : K) = i (traceFrobX Y₀))
    (hyW₂ : (f₂ (a₂ (traceFrobY W₂)) : K) = i (traceFrobY Y₀))
    (ht₂ : (g₂ (c₂ (traceFrobT W₂)) : K) = j (traceFrobT Y₀))
    (hz₂ : (g₂ (c₂ (traceFrobZ W₂)) : K) = j (traceFrobZ Y₀))

    [Y₀.IsElliptic] {F : Type u} [Field F] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    [Algebra.IsAlgebraic (ZMod p) F] (ρ : O →+* F) (sur : Function.Surjective ρ)
    (ι : F →+* κ) (hρ : algebraMap O κ = ι.comp ρ) (s : Finset O) (ζ : F),
    ∃ (dR : R) (dR₂ : R₂) (bR : S) (eR : R) (bR₂ : S₂) (eR₂ : R₂) (n : ℕ),
      TransportReferenceIntegral O x y p₁ q dR.val eR.val bR.val n ∧
      TransportReferenceIntegral O₂ x₂ y₂ p₂ q₂ dR₂.val eR₂.val bR₂.val n ∧
    ∃ (b : pdInfinityRing W) (e d : W.CoordinateRing)
      (b₂ : pdInfinityRing W₂) (e₂ d₂ : W₂.CoordinateRing),
      c b = bR ∧ a e = eR ∧ a d = dR ∧ c₂ b₂ = bR₂ ∧ a₂ e₂ = eR₂ ∧ a₂ d₂ = dR₂ ∧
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
        (fun i => map (algebraMap k κ) (v i)) ∧
    ∃ P : Fin 4 → MvPolynomial (Fin 2) (transportPreimage (ι.comp ρ) k),
      ∀ i, map (transportPreimageMap (ι.comp ρ) k) (P i) = v i ∧
        map (algebraMap O κ) (map (transportPreimage (ι.comp ρ) k).subtype (P i)) =
          map (algebraMap k κ) (v i) ∧
        ∀ (A : Type u) [CommRing A] (q : O →+* A),
          (∀ d : Fin 2 →₀ ℕ,
            (map q (map (transportPreimage (ι.comp ρ) k).subtype (P i))).coeff d =
              q (((P i).coeff d).val)) ∧
          ∀ (red : A →+* κ), red.comp q = algebraMap O κ →
            map red (map q (map (transportPreimage (ι.comp ρ) k).subtype (P i))) =
              map (algebraMap k κ) (v i) ∧
            ∀ (L : Type u) [Field L] (σ : κ →+* L),
              map (σ.comp red) (map q (map (transportPreimage (ι.comp ρ) k).subtype (P i))) =
                map (σ.comp (algebraMap k κ)) (v i) := by
  intro R S Y z R₂ S₂ Y₂ z₂ f g sf ker fy gz gs compat f₂ g₂ sf₂ ker₂ fy₂ gz₂ gs₂ compat₂
  intro inc num den num₂ den₂ eq₁ eq₂ nz nz₂ same ha hb ha₂ hb₂
  intro _ _ Y₀ i j hi hj W eqW a c sa sc hc hcI hx hyW ht hz
  intro W₂ eqW₂ a₂ c₂ sa₂ sc₂ hc₂ hcI₂ hx₂ hyW₂ ht₂ hz₂
  intro _ F _ p _ _ _ ρ sur ι hρ s ζ
  have result := firstJointLayer27 (p:=p) O O₂ W₀ atlas X' Y' ox oy eq x y hy
    a₁ aTwo a₃ a₄ a₆ hx3 x₂ y₂ hy₂ c₁ cTwo c₃ c₄ c₆ hx4 p₁ q p₂ q₂ nq nq₂
    f g sf ker fy gz gs compat f₂ g₂ sf₂ ker₂ fy₂ gz₂ gs₂ compat₂
    num den num₂ den₂ eq₁ eq₂ nz nz₂ same ha hb ha₂ hb₂
    Y₀ i j hi hj W eqW a c sa sc hc hcI hx hyW ht hz
    W₂ eqW₂ a₂ c₂ sa₂ sc₂ hc₂ hcI₂ hx₂ hyW₂ ht₂ hz₂ ρ sur ι hρ s ζ
  obtain ⟨dR,dR₂,bR,eR,bR₂,eR₂,n,h₁,h₂,b,e,d,b₂,e₂,d₂,
    cB,aE,aD,cB₂,aE₂,aD₂,k,fin,onto,hs,hζ,Z,hZ,hW,hW₂,B,E,D,v,hv,hv₁,hv₂,P,hP⟩ := result
  refine ⟨dR,dR₂,bR,eR,bR₂,eR₂,n,h₁,h₂,b,e,d,b₂,e₂,d₂,
    cB,aE,aD,cB₂,aE₂,aD₂,k,fin,onto,hs,hζ,Z,hZ,hW,hW₂,B,E,D,v,hv,hv₁,hv₂,P,?_⟩
  intro l
  refine ⟨(hP l).1,(hP l).2.1,?_⟩
  intro A _ qA
  refine ⟨((hP l).2.2 A qA).1,?_⟩
  intro red hred
  have heq := ((hP l).2.2 A qA).2 red hred
  refine ⟨heq,?_⟩
  intro L _ σ
  have h := congrArg (MvPolynomial.map σ) heq
  simp only [MvPolynomial.map_map] at h ⊢
  exact h
#print axioms firstJointLayerBase27
end Q484.Crystal.NeroFirstCopy



