import Q484.CrystalFull.TransportTorsorJointEquivPadic29
import Q484.CrystalFull.TransportTorsorJointEquivLayers28
import Q484.CrystalFull.TransportTorsorJointEquiv27
import Q484.CrystalFull.TransportTorsorJointTwoLayers27
namespace Q484.Crystal.NeroFirstCopy
open scoped QuotientGroup
open Q484.CrystalFull MvPolynomial IsLocalRing
universe u
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
theorem firstJointEvalSource29 (O : Type u) [CommRing O] [IsLocalRing O]
    {M : Type u} [Field M] [Algebra O M]
    (O₂ : Type u) [CommRing O₂] [IsLocalRing O₂]
    {M₂ : Type u} [Field M₂] [Algebra O₂ M₂]
    {κ K : Type u} [Field κ] [Field K] [Algebra κ K]
    {L : Type u} [Field L] (emb : K →+* L)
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
    RingHom.ker f ≤ Ideal.map (algebraMap O R) (IsLocalRing.maximalIdeal O) →
    (f Y : K) = Y' →
    (∀ (n : ℕ) (num : R) (den : S), (num:M) = y^n*(den:M) → (f num : K) = Y'^n*(g den : K)) →
    ∀ (f₂ : R₂ →+* Algebra.adjoin κ ({X',Y'} : Set K))
      (g₂ : S₂ →+* Algebra.adjoin κ ({X'/Y',Y'⁻¹} : Set K)),
    RingHom.ker f₂ ≤ Ideal.map (algebraMap O₂ R₂) (IsLocalRing.maximalIdeal O₂) →
    (f₂ Y₂ : K) = Y' →
    (∀ (n : ℕ) (num : R₂) (den₂ : S₂), (num:M₂) = y₂^n*(den₂:M₂) → (f₂ num : K) = Y'^n*(g₂ den₂ : K)) →
    let inc := (Algebra.adjoin κ ({X',Y'} : Set K)).val.toRingHom
    ∀ (num den : R) (num₂ den₂ : R₂), den.val*q = num.val → den₂.val*q₂ = num₂.val →
    inc (f den) ≠ 0 → inc (f₂ den₂) ≠ 0 → emb (inc (f num)) / emb (inc (f den)) =
      emb (inc (f₂ num₂)) / emb (inc (f₂ den₂)) →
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
    (e : ResidueField O ≃+* κ) (e₂ : ResidueField O₂ ≃+* κ)
    (he : ∀ x, e (residue O x) = algebraMap O κ x)
    (he₂ : ∀ x, e₂ (residue O₂ x) = algebraMap O₂ κ x)
    (xi : i (traceFrobX Y₀) = X') (yi : i (traceFrobY Y₀) = Y')
    (ti : j (traceFrobT Y₀) = X'/Y') (zi : j (traceFrobZ Y₀) = Y'⁻¹)

    (W : WeierstrassCurve.Affine O) (eq : W.map (algebraMap O κ) = Y₀)
    (i₀ : W.CoordinateRing →ₐ[O] M) (j₀ : pdInfinityRing W →ₐ[O] M)
    (ix : i₀ (traceFrobX W) = x) (iy : i₀ (traceFrobY W) = y)
    (jt : j₀ (traceFrobT W) = x/y) (jz : j₀ (traceFrobZ W) = y⁻¹)
    (hc : ∀ x, (f (algebraMap O R x) : K) = algebraMap κ K (algebraMap O κ x))
    (hx : (f (⟨x,Algebra.subset_adjoin (by simp)⟩ : R) : K) = i (traceFrobX Y₀))

    (W₂ : WeierstrassCurve.Affine O₂) (eq₂ : W₂.map (algebraMap O₂ κ) = Y₀)
    (i₂ : W₂.CoordinateRing →ₐ[O₂] M₂) (j₂ : pdInfinityRing W₂ →ₐ[O₂] M₂)
    (ix₂ : i₂ (traceFrobX W₂) = x₂) (iy₂ : i₂ (traceFrobY W₂) = y₂)
    (jt₂ : j₂ (traceFrobT W₂) = x₂/y₂) (jz₂ : j₂ (traceFrobZ W₂) = y₂⁻¹)
    (hc₂ : ∀ x, (f₂ (algebraMap O₂ R₂ x) : K) = algebraMap κ K (algebraMap O₂ κ x))
    (hx₂ : (f₂ (⟨x₂,Algebra.subset_adjoin (by simp)⟩ : R₂) : K) = i (traceFrobX Y₀))

    [Y₀.IsElliptic] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) (ResidueField O)]
    [Algebra.IsAlgebraic (ZMod p) (ResidueField O)]
    (s : Finset O) (ζ : ResidueField O),
    ∃ (dR : R) (dR₂ : R₂) (bR : S) (eR : R) (bR₂ : S₂) (eR₂ : R₂) (n : ℕ),
      TransportReferenceIntegral O x y p₁ q dR.val eR.val bR.val n ∧
      TransportReferenceIntegral O₂ x₂ y₂ p₂ q₂ dR₂.val eR₂.val bR₂.val n ∧
    ∃ (b : pdInfinityRing W) (ecoord d : W.CoordinateRing)
      (b₂ : pdInfinityRing W₂) (ecoord₂ d₂ : W₂.CoordinateRing),
      j₀ b = bR.val ∧ i₀ ecoord = eR.val ∧ i₀ d = dR.val ∧ j₂ b₂ = bR₂.val ∧ i₂ ecoord₂ = eR₂.val ∧ i₂ d₂ = dR₂.val ∧
    ∃ k : Subfield κ, Finite k ∧ Function.Surjective (transportPreimageMap (e.toRingHom.comp (residue O)) k) ∧
      (∀ x ∈ s, x ∈ transportPreimage (e.toRingHom.comp (residue O)) k) ∧ e.toRingHom ζ ∈ k ∧
      ∃ (Y : WeierstrassCurve.Affine k), Y.IsElliptic ∧
      W.map (algebraMap O κ) = Y.map (algebraMap k κ) ∧
      W₂.map (algebraMap O₂ κ) = Y.map (algebraMap k κ) ∧
    ∃ (B : pdInfinityRing Y) (E D : Y.CoordinateRing),
    ∃ v : Fin 4 → MvPolynomial (Fin 2) k, firstFourEval25 Y B E D v ∧
      firstFourEval25 (W.map (algebraMap O κ)) ((traceCurveExtension W κ).infinity b)
        ((traceCurveExtension W κ).affine ecoord) ((traceCurveExtension W κ).affine d)
        (fun i => map (algebraMap k κ) (v i)) ∧
      firstFourEval25 (W₂.map (algebraMap O₂ κ)) ((traceCurveExtension W₂ κ).infinity b₂)
        ((traceCurveExtension W₂ κ).affine ecoord₂) ((traceCurveExtension W₂ κ).affine d₂)
        (fun i => map (algebraMap k κ) (v i)) ∧
    ∃ (P : Fin 4 → MvPolynomial (Fin 2) O) (P₂ : Fin 4 → MvPolynomial (Fin 2) O₂),
      ∀ N : ℕ,
        let I := (Ideal.span {(p : O)}) ^ (N+1)
        let J := (Ideal.span {(p : O₂)}) ^ (N+1)
        ∃ (r : (O ⧸ I) →+* κ) (t : (O₂ ⧸ J) →+* κ),
          r.comp (Ideal.Quotient.mk I) = algebraMap O κ ∧
          t.comp (Ideal.Quotient.mk J) = algebraMap O₂ κ ∧
          ∀ i, map r (map (Ideal.Quotient.mk I) (P i)) = map (algebraMap k κ) (v i) ∧
            map t (map (Ideal.Quotient.mk J) (P₂ i)) = map (algebraMap k κ) (v i) ∧
            ∀ (A : Type u) [CommRing A] (f g : κ →+* A),
              f.comp (algebraMap k κ) = g.comp (algebraMap k κ) →
              ∀ (z : Fin 2 → O) (w : Fin 2 → O₂),
              (∀ d, f (algebraMap O κ (z d)) = g (algebraMap O₂ κ (w d))) →
              MvPolynomial.eval₂ (f.comp r) (fun d => f (algebraMap O κ (z d)))
                (map (Ideal.Quotient.mk I) (P i)) =
              MvPolynomial.eval₂ (g.comp t) (fun d => g (algebraMap O₂ κ (w d)))
                (map (Ideal.Quotient.mk J) (P₂ i)) := by
  intro R S Y z R₂ S₂ Y₂ z₂ f g ker fy compat f₂ g₂ ker₂ fy₂ compat₂
  intro inc num den num₂ den₂ eq₁ eq₂ nz nz₂ same ha hb ha₂ hb₂
  intro _ _ Y₀ i j hi hj e e₂ he he₂ xi yi ti zi
  intro W eqW i₀ j₀ ix iy jt jz hc hx
  intro W₂ eqW₂ i₂ j₂ ix₂ iy₂ jt₂ jz₂ hc₂ hx₂
  intro _ p _ _ _ s ζ
  have joint := firstJointEquivPadic29 (M:=M) (M₂:=M₂) (κ:=κ) (K:=K) (L:=L)
    O O₂ emb W₀ atlas X' Y' ox oy eq x y hy a₁ aTwo a₃ a₄ a₆ hx3
    x₂ y₂ hy₂ c₁ cTwo c₃ c₄ c₆ hx4 p₁ q p₂ q₂ nq nq₂
    f g ker fy compat f₂ g₂ ker₂ fy₂ compat₂
    num den num₂ den₂ eq₁ eq₂ nz nz₂ same ha hb ha₂ hb₂
    Y₀ i j hi hj e e₂ he he₂ xi yi ti zi
    W eqW i₀ j₀ ix iy jt jz hc hx
    W₂ eqW₂ i₂ j₂ ix₂ iy₂ jt₂ jz₂ hc₂ hx₂
    (p:=p) s ζ
  revert joint
  iterate 7 (apply Exists.imp; intro)
  iterate 2 (apply And.imp_right)
  iterate 6 (apply Exists.imp; intro)
  iterate 6 (apply And.imp_right)
  apply Exists.imp
  intro k
  iterate 4 (apply And.imp_right)
  apply Exists.imp
  intro curve
  iterate 3 (apply And.imp_right)
  iterate 3 (apply Exists.imp; intro)
  apply Exists.imp
  intro v
  iterate 3 (apply And.imp_right)
  apply Exists.imp
  intro P
  apply Exists.imp
  intro P₂ layers N I J
  obtain ⟨r,t,hr,ht,h⟩ := layers N
  refine ⟨r,t,hr,ht,?_⟩
  intro l
  obtain ⟨hl,hl₂,hbase⟩ := h l
  refine ⟨hl,hl₂,?_⟩
  intro A _ f g hfg z w hzw
  have hz : (fun d => f (algebraMap O κ (z d))) =
      (fun d => g (algebraMap O₂ κ (w d))) := funext hzw
  rw [hz]
  have hleft : MvPolynomial.eval₂ (f.comp r) (fun d => g (algebraMap O₂ κ (w d)))
      (map (Ideal.Quotient.mk I) (P l)) =
      MvPolynomial.eval₂ (f.comp (algebraMap k κ)) (fun d => g (algebraMap O₂ κ (w d))) (v l) := by
    simpa only [MvPolynomial.eval₂_map] using
      congrArg (MvPolynomial.eval₂ f (fun d => g (algebraMap O₂ κ (w d)))) hl
  have hright : MvPolynomial.eval₂ (g.comp t) (fun d => g (algebraMap O₂ κ (w d)))
      (map (Ideal.Quotient.mk J) (P₂ l)) =
      MvPolynomial.eval₂ (g.comp (algebraMap k κ)) (fun d => g (algebraMap O₂ κ (w d))) (v l) := by
    simpa only [MvPolynomial.eval₂_map] using
      congrArg (MvPolynomial.eval₂ g (fun d => g (algebraMap O₂ κ (w d)))) hl₂
  rw [hfg] at hleft
  exact hleft.trans hright.symm
#print axioms firstJointEvalSource29
end Q484.Crystal.NeroFirstCopy
