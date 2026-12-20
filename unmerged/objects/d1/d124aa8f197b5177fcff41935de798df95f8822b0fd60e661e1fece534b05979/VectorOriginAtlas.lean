import Q484.HeightFull.VectorOriginEquation
import Q484.HeightFull.VectorAffineImage
import Q484.HeightFull.VectorOriginIdentity
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry MvPolynomial
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

theorem vectorOriginAtlas {K F : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} (E : VectorExtension A) (univ : E.universal) (d : Fin E.degree)
    {U V W : Over (Spec (.of K))} {a : W ⟶ U} {b : W ⟶ V}
    {p : U ⟶ A.variety} {q : V ⟶ A.variety}
    (sq : IsPushout a b p q) (t : schemePoints E.total U) (r : schemePoints E.total V)
    (ht : t.toMul ≫ E.projection = p) (hr : r.toMul ≫ E.projection = q)
    {R : Type} [CommRing R] [Algebra K R]
    [Algebra K Γ(V.left, ⊤)] [Algebra R Γ(V.left, ⊤)] [IsScalarTower K R Γ(V.left, ⊤)]
    (s w h : R) [IsLocalization.Away h Γ(V.left, ⊤)]
    (a₄ a₆ : K) (eqh : h = 1 - algebraMap K R a₄ * s * w - algebraMap K R a₆ * w^2)
    (eqw : w*h = s^3) (gen : Algebra.adjoin K ({s,w} : Set R) = ⊤)
    [Algebra Γ(V.left, ⊤) Γ(W.left, ⊤)]
    (alg : ∀ f, algebraMap Γ(V.left, ⊤) Γ(W.left, ⊤) f = b.left.appTop f)
    [IsLocalization.Away (algebraMap R Γ(V.left, ⊤) s) Γ(W.left, ⊤)]
    (j : Γ(W.left, ⊤) →+* F) (hj : Function.Injective j)
    (const : ∀ k : K, j (baseConstant W k) = algebraMap K F k)
    (cv : ∀ k : K, algebraMap K Γ(V.left, ⊤) k = baseConstant V k)
    (x y : Γ(U.left, ⊤))
    (hx : a.left.appTop x * b.left.appTop (algebraMap R Γ(V.left, ⊤) w) =
      b.left.appTop (algebraMap R Γ(V.left, ⊤) s))
    (hy : a.left.appTop y * b.left.appTop (algebraMap R Γ(V.left, ⊤) w) = 1) :
    let u := algebraMap R Γ(V.left, ⊤) s
    ∃ (D : Fin E.degree → Γ(W.left, ⊤)) (v : Fin E.degree → Γ(U.left, ⊤))
      (g : Fin E.degree → Γ(V.left, ⊤)) (c : Fin E.degree → K),
      restrictPoints E.total a t - restrictPoints E.total b r = E.kernel W D ∧ c ≠ 0 ∧
      ∀ i, (D i - a.left.appTop (v i) - b.left.appTop (g i)) * b.left.appTop u =
        baseConstant W (c i) := by
  intro u
  let φ := (j.comp (algebraMap Γ(V.left, ⊤) Γ(W.left, ⊤))).comp (algebraMap R Γ(V.left, ⊤))
  have c (k : K) : j (algebraMap Γ(V.left, ⊤) Γ(W.left, ⊤)
      (algebraMap K Γ(V.left, ⊤) k)) = algebraMap K F k := by
    rw [alg,cv,← const]
    apply congrArg j
    change (b.left ≫ V.hom).appTop ((Scheme.ΓSpecIso (.of K)).inv k) = _
    rw [Over.w b]
    rfl
  obtain ⟨eh,ew,nh,ns,origin⟩ := vectorOriginEquation s w h a₄ a₆ eqh eqw gen j c
  have e (z : R) : φ z = j (b.left.appTop (algebraMap R Γ(V.left, ⊤) z)) := by
    simp only [φ,RingHom.comp_apply,alg]
  have nw : φ w ≠ 0 := fun hz => pow_ne_zero 3 ns (by
    change φ s ^ 3 = 0
    rw [← ew,hz,zero_mul])
  have ex : j (a.left.appTop x) = φ s / φ w := by
    apply (eq_div_iff nw).mpr
    rw [e,e,← map_mul,hx]
  have ey : j (a.left.appTop y) = (φ w)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [e,← map_mul,hy,map_one]
  exact vectorOriginIdentity E univ d sq t r ht hr (φ s) (φ w) (φ h) a₄ a₆
    eh ew nh ns j hj (vectorAffineImage a _ _ j const x y ex ey)
    (fun z => by simpa only [alg] using origin z) alg u (e s).symm const

#print axioms vectorOriginAtlas
end Q484.HeightFull

