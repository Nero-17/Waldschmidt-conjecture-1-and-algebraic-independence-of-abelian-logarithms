import Q484.HeightFull.VectorResidue
import Q484.HeightFull.VectorOriginResidue
import Q484.HeightFull.VectorOriginFinite
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry MvPolynomial
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

theorem vectorOriginChart {K F : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} (E : VectorExtension A) (univ : E.universal) (d : Fin E.degree)
    {U V W : Over (Spec (.of K))} {a : W ⟶ U} {b : W ⟶ V}
    {p : U ⟶ A.variety} {q : V ⟶ A.variety}
    (sq : IsPushout a b p q) (t : schemePoints E.total U) (r : schemePoints E.total V)
    (ht : t.toMul ≫ E.projection = p) (hr : r.toMul ≫ E.projection = q)
    (D : Fin E.degree → Γ(W.left, ⊤))
    (transition : restrictPoints E.total a t - restrictPoints E.total b r = E.kernel W D)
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
    (hu : j (b.left.appTop u) = s) :
    ∃ (v : Fin E.degree → Γ(U.left, ⊤)) (c : Fin E.degree → K), c ≠ 0 ∧
      ∀ i, ∃ g : Γ(V.left, ⊤),
        j (D i - a.left.appTop (v i)) - algebraMap K F (c i) / s = j (b.left.appTop g) := by
  let R := Algebra.adjoin K ({s,w,h⁻¹} : Set F)
  have hw : w ≠ 0 := by
    intro e
    rw [e,zero_mul] at eqw
    exact pow_ne_zero 3 hs eqw.symm
  have curve : (-w⁻¹)^2 = (s/w)^3 + algebraMap K F a₄ * (s/w) + algebraMap K F a₆ := by
    field_simp
    linear_combination eqw - w * eqh
  have param : s * (-w⁻¹) = -(s/w) := by rw [mul_neg,div_eq_mul_inv]
  have hsR : s ∈ R := Algebra.subset_adjoin (by simp)
  obtain ⟨res,hx⟩ := vectorOriginResidue s w h a₄ a₆ eqh eqw nh
  have inv : (s/w)⁻¹ ∈ R := by rw [inv_div]; exact hx
  have reg (f : Γ(W.left, ⊤)) (hf : j f ∈ R) : ∃ g : Γ(V.left, ⊤), b.left.appTop g = f := by
    obtain ⟨g,hg⟩ := (origin _).mp hf
    exact ⟨g,hj hg⟩
  have mem (g : Γ(V.left, ⊤)) : j (algebraMap Γ(V.left, ⊤) Γ(W.left, ⊤) g) ∈ R :=
    (origin _).mpr ⟨g,by rw [alg]⟩
  obtain ⟨v,c,hc,hv⟩ := vectorResidue E univ d sq t r ht hr D transition R s (s/w)
    (-w⁻¹) a₄ a₆ curve param (div_ne_zero hs hw) hs hsR inv res j
    (by rw [neg_neg]; exact aff) reg
    (fun i => vectorOriginFinite R u j s (by rw [alg,hu]) mem (D i))
  refine ⟨v,c,hc,fun i => ?_⟩
  obtain ⟨g,hg⟩ := (origin _).mp (hv i)
  exact ⟨g,hg.symm⟩

#print axioms vectorOriginChart
end Q484.HeightFull
