import Q484.Crystal.TraceOpenMorphism

namespace Q484.Crystal
open WeierstrassCurve.Affine Polynomial
noncomputable section
variable {L : Type*} [Field L] (V : WeierstrassCurve.Affine L)

private theorem traceAffineEvalEq (x y : L) :
    V.polynomial.eval₂ (aeval x : L[X] →ₐ[L] L).toRingHom y = 0 ↔ V.Equation x y := by
  simp only [WeierstrassCurve.Affine.polynomial,eval₂_sub,eval₂_add,eval₂_mul,
    eval₂_pow,eval₂_X,eval₂_C]
  change y^2 + aeval x (C V.a₁ * X + C V.a₃) * y -
    aeval x (X^3 + C V.a₂ * X^2 + C V.a₄ * X + C V.a₆) = 0 ↔ _
  simp only [map_add,map_mul,map_pow,aeval_X,aeval_C,add_mul,← add_assoc]
  exact (V.equation_iff' _ _).symm

private theorem traceAffineEvalExists (x : {x : V.Point // x ≠ 0}) :
    ∃ f : V.CoordinateRing →ₐ[L] L, f ∘ traceRingCoords V = affineCoords V x.val := by
  rcases x with ⟨x,hx⟩
  cases x with
  | zero => exact (hx rfl).elim
  | some u v h =>
    have he := (traceAffineEvalEq V u v).mpr h.1
    refine ⟨AdjoinRoot.liftAlgHom V.polynomial (aeval u) v he, ?_⟩
    funext b
    cases b
    · exact (AdjoinRoot.liftAlgHom_of V.polynomial (aeval u) v he X).trans (aeval_X u)
    · exact AdjoinRoot.liftAlgHom_root V.polynomial (aeval u) v he

theorem traceAffineHomExt (f g : V.CoordinateRing →ₐ[L] L)
    (h : f ∘ traceRingCoords V = g ∘ traceRingCoords V) : f = g := by
  have he : f.comp (AdjoinRoot.ofAlgHom L V.polynomial) =
      g.comp (AdjoinRoot.ofAlgHom L V.polynomial) :=
    Polynomial.algHom_ext (congrFun h false)
  have hp (p : L[X]) : f (algebraMap L[X] V.CoordinateRing p) =
      g (algebraMap L[X] V.CoordinateRing p) := DFunLike.congr_fun he p
  have hy : f (AdjoinRoot.root V.polynomial) = g (AdjoinRoot.root V.polynomial) :=
    congrFun h true
  apply AlgHom.ext
  intro a
  obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq a
  change f (p • (1 : V.CoordinateRing) + q • AdjoinRoot.root V.polynomial) =
    g (p • (1 : V.CoordinateRing) + q • AdjoinRoot.root V.polynomial)
  simp only [Algebra.smul_def,map_add,map_mul,map_one,hp,hy]

variable [V.IsElliptic]

theorem traceAffineHomPoint (f : V.CoordinateRing →ₐ[L] L) :
    ∃ x : {x : V.Point // x ≠ 0}, f ∘ traceRingCoords V = affineCoords V x.val := by
  let u := f (AdjoinRoot.of V.polynomial X)
  let v := f (AdjoinRoot.root V.polynomial)
  have he : f.comp (AdjoinRoot.ofAlgHom L V.polynomial) = aeval u :=
    Polynomial.algHom_ext (aeval_X u).symm
  have eq : V.Equation u v := by
    apply (traceAffineEvalEq V u v).mp
    rw [← he]
    change V.polynomial.eval₂ (f.toRingHom.comp (AdjoinRoot.of V.polynomial))
      (f.toRingHom (AdjoinRoot.root V.polynomial)) = 0
    have h := congrArg f.toRingHom (AdjoinRoot.eval₂_root V.polynomial)
    rw [hom_eval₂,map_zero] at h
    exact h
  have hs : V.Nonsingular u v := by rwa [← equation_iff_nonsingular]
  refine ⟨⟨.some u v hs,by intro h; cases h⟩,?_⟩
  funext b
  cases b <;> rfl

def traceAffinePoints : {x : V.Point // x ≠ 0} ≃ (V.CoordinateRing →ₐ[L] L) where
  toFun x := (traceAffineEvalExists V x).choose
  invFun f := (traceAffineHomPoint V f).choose
  right_inv f := traceAffineHomExt V _ _
    (((traceAffineEvalExists V _).choose_spec).trans (traceAffineHomPoint V f).choose_spec.symm)
  left_inv x := by
    let f := (traceAffineEvalExists V x).choose
    have h := (traceAffineHomPoint V f).choose_spec.symm.trans
      (traceAffineEvalExists V x).choose_spec
    apply Subtype.ext
    change (traceAffineHomPoint V f).choose.val = x.val
    generalize (traceAffineHomPoint V f).choose = y at h ⊢
    rcases x with ⟨x,hx⟩
    rcases y with ⟨y,hy⟩
    cases x with
    | zero => exact (hx rfl).elim
    | some a b ha =>
      cases y with
      | zero => exact (hy rfl).elim
      | some c d hc =>
        have h₁ : c = a := congrFun h false
        have h₂ : d = b := congrFun h true
        subst c
        subst d
        rfl

theorem traceAffinePoints_coords (x : {x : V.Point // x ≠ 0}) :
    (traceAffinePoints V x) ∘ traceRingCoords V = affineCoords V x.val :=
  (traceAffineEvalExists V x).choose_spec

end
end Q484.Crystal
