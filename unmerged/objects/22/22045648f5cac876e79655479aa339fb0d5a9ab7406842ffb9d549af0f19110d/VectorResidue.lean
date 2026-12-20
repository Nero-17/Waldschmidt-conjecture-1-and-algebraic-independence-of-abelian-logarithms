import Q484.HeightFull.VectorCechNonzero
import Q484.HeightFull.VectorShortReduce

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry MvPolynomial
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

theorem vectorResidue {K F : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} (E : VectorExtension A) (univ : E.universal) (d : Fin E.degree)
    {U V W : Over (Spec (.of K))} {a : W ⟶ U} {b : W ⟶ V}
    {p : U ⟶ A.variety} {q : V ⟶ A.variety}
    (sq : IsPushout a b p q) (t : schemePoints E.total U) (r : schemePoints E.total V)
    (ht : t.toMul ≫ E.projection = p) (hr : r.toMul ≫ E.projection = q)
    (D : Fin E.degree → Γ(W.left, ⊤))
    (transition : restrictPoints E.total a t - restrictPoints E.total b r = E.kernel W D)
    (R : Subalgebra K F) (s x y : F) (a₄ a₆ : K)
    (curve : y^2 = x^3 + algebraMap K F a₄ * x + algebraMap K F a₆)
    (parameter : s*y = -x) (hx : x ≠ 0) (hs : s ≠ 0)
    (hsR : s ∈ R) (hu : x⁻¹ ∈ R)
    (res : ∀ z ∈ R, ∃ c : K, ∃ w ∈ R, z = algebraMap K F c + s * w)
    (j : Γ(W.left, ⊤) →+* F)
    (aff : ∀ P : MvPolynomial (Fin 2) K, ∃ v : Γ(U.left, ⊤),
      j (a.left.appTop v) = aeval ![x,-y] P)
    (reg : ∀ f : Γ(W.left, ⊤), j f ∈ R → ∃ w : Γ(V.left, ⊤), b.left.appTop w = f)
    (finite : ∀ i, ∃ n : ℕ, s^n * j (D i) ∈ R) :
    ∃ (v : Fin E.degree → Γ(U.left, ⊤)) (c : Fin E.degree → K), c ≠ 0 ∧
      ∀ i, j (D i - a.left.appTop (v i)) - algebraMap K F (c i) / s ∈ R := by
  classical
  have one (i : Fin E.degree) : ∃ (v : Γ(U.left, ⊤)) (c : K),
      j (D i - a.left.appTop v) - algebraMap K F c / s ∈ R := by
    obtain ⟨n,hn⟩ := finite i
    obtain ⟨P,c,hc⟩ := vectorShortReduce R s x y a₄ a₆ curve parameter hx hs hsR hu res n _ hn
    obtain ⟨v,hv⟩ := aff P
    exact ⟨v,c,by rw [map_sub,hv]; exact hc⟩
  choose v c hv using one
  refine ⟨v,c,?_,hv⟩
  intro h
  have lift (i : Fin E.degree) : ∃ w : Γ(V.left, ⊤),
      b.left.appTop w = a.left.appTop (v i) - D i := by
    apply reg
    rw [← neg_sub,map_neg]
    apply R.neg_mem
    simpa only [h,Pi.zero_apply,map_zero,zero_div,sub_zero] using hv i
  choose w hw using lift
  apply vectorCechNonzero E univ d sq t r ht hr v w
  rw [transition]
  congr 1
  funext i
  rw [hw,sub_sub_cancel]

#print axioms vectorResidue
end Q484.HeightFull
