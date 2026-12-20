import Q484.HeightFull.VectorOriginChart
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry MvPolynomial
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

theorem vectorOriginIdentity {K F : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} (E : VectorExtension A) (univ : E.universal) (d : Fin E.degree)
    {U V W : Over (Spec (.of K))} {a : W ⟶ U} {b : W ⟶ V}
    {p : U ⟶ A.variety} {q : V ⟶ A.variety}
    (sq : IsPushout a b p q) (t : schemePoints E.total U) (r : schemePoints E.total V)
    (ht : t.toMul ≫ E.projection = p) (hr : r.toMul ≫ E.projection = q)
    (s w h : F) (a₄ a₆ : K)
    (eqh : h = 1 - algebraMap K F a₄ * s * w - algebraMap K F a₆ * w^2)
    (eqw : w*h = s^3) (nh : h ≠ 0) (hs : s ≠ 0)
    (j : Γ(W.left, ⊤) →+* F) (hj : Function.Injective j)
    (aff : ∀ P : MvPolynomial (Fin 2) K, ∃ v : Γ(U.left, ⊤),
      j (a.left.appTop v) = aeval ![s/w,w⁻¹] P)
    (origin : ∀ z, z ∈ Algebra.adjoin K ({s,w,h⁻¹} : Set F) ↔
      ∃ f : Γ(V.left, ⊤), j (b.left.appTop f) = z)
    [Algebra Γ(V.left, ⊤) Γ(W.left, ⊤)]
    (alg : ∀ f, algebraMap Γ(V.left, ⊤) Γ(W.left, ⊤) f = b.left.appTop f)
    (u : Γ(V.left, ⊤)) [IsLocalization.Away u Γ(W.left, ⊤)]
    (hu : j (b.left.appTop u) = s)
    (const : ∀ k : K, j (baseConstant W k) = algebraMap K F k) :
    ∃ (D : Fin E.degree → Γ(W.left, ⊤)) (v : Fin E.degree → Γ(U.left, ⊤))
      (g : Fin E.degree → Γ(V.left, ⊤)) (c : Fin E.degree → K),
      restrictPoints E.total a t - restrictPoints E.total b r = E.kernel W D ∧ c ≠ 0 ∧
      ∀ i, (D i - a.left.appTop (v i) - b.left.appTop (g i)) * b.left.appTop u =
        baseConstant W (c i) := by
  have he : restrictPoints E.total a t - restrictPoints E.total b r ∈ (E.project W).ker := by
    rw [AddMonoidHom.mem_ker,map_sub,sub_eq_zero]
    apply Additive.toMul.injective
    change (a ≫ t.toMul) ≫ E.projection = (b ≫ r.toMul) ≫ E.projection
    rw [Category.assoc,Category.assoc,ht,hr,sq.w]
  rw [E.project_kernel] at he
  obtain ⟨D,hD⟩ := he
  obtain ⟨v,c,hc,hg⟩ := vectorOriginChart E univ d sq t r ht hr D hD.symm s w h
    a₄ a₆ eqh eqw nh hs j hj aff origin alg u hu
  choose g eg using hg
  refine ⟨D,v,g,c,hD.symm,hc,fun i => hj ?_⟩
  rw [map_mul,map_sub,hu,const,← eg i,sub_sub_cancel,div_mul_cancel₀ _ hs]

#print axioms vectorOriginIdentity
end Q484.HeightFull
