import Q484.Crystal.ExceptionNeroSectionMap

open CategoryTheory AlgebraicGeometry Opposite Polynomial
namespace Q484.Crystal
universe u
variable {L : Type u} [Field L] [IsAlgClosed L]

set_option backward.isDefEq.respectTransparency false in
theorem exceptionNeroSectionZero (A : Over (Spec (CommRingCat.of L)))
    [LocallyOfFiniteType A.hom] [AlgebraicGeometry.IsReduced A.left]
    (z : Γ(A.left, ⊤))
    (hz : ∀ p : Spec (CommRingCat.of L) ⟶ A.left, p ≫ A.hom = 𝟙 _ →
      p.appTop z = 0) : z = 0 := by
  let ι := CommRingCat.ofHom (algebraMap L L[X])
  let t := Spec.map ι
  letI : LocallyOfFiniteType t := by
    change LocallyOfFiniteType (Spec.map ι)
    apply HasRingHomProperty.Spec_iff.mpr
    exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType L L[X])
  let φ (w : Γ(A.left, ⊤)) := CommRingCat.ofHom (eval₂RingHom (exceptionNeroScalars A) w)
  let g (w : Γ(A.left, ⊤)) :=
    (ΓSpec.adjunction.homEquiv A.left (op (CommRingCat.of L[X]))) (φ w).op
  have base (w : Γ(A.left, ⊤)) : g w ≫ t = A.hom := by
    have e : ι ≫ φ w =
        ((ΓSpec.adjunction.homEquiv A.left (op (CommRingCat.of L))).symm A.hom).unop := by
      ext a
      change eval₂RingHom (exceptionNeroScalars A) w (C a) = exceptionNeroScalars A a
      simp
    calc
      _ = (ΓSpec.adjunction.homEquiv A.left (op (CommRingCat.of L))) (ι ≫ φ w).op :=
        (ΓSpec.adjunction.homEquiv_naturality_right (φ w).op ι.op).symm
      _ = A.hom := by rw [e]; exact Equiv.apply_symm_apply _ _
  have ge : g z = g 0 := by
    letI : LocallyOfFiniteType (g z ≫ t) := by rw [base]; infer_instance
    refine ext_of_apply_eq t Set.univ isOpen_univ.isLocallyClosed dense_univ ?_
      ((base z).trans (base 0).symm)
    intro a _ ha
    let p := pointOfClosedPoint A.hom a ha
    have hp := hz p (pointOfClosedPoint_comp A.hom a ha)
    have ep : φ z ≫ p.appTop = φ 0 ≫ p.appTop := by
      apply ConcreteCategory.hom_ext
      intro r
      change p.appTop.hom (r.eval₂ (exceptionNeroScalars A) z) =
        p.appTop.hom (r.eval₂ (exceptionNeroScalars A) 0)
      change p.appTop.hom z = 0 at hp
      rw [hom_eval₂,hom_eval₂,hp,map_zero]
    have eq : p ≫ g z = p ≫ g 0 := by
      change p ≫ ΓSpec.adjunction.homEquiv _ _ (φ z).op =
        p ≫ ΓSpec.adjunction.homEquiv _ _ (φ 0).op
      rw [← ΓSpec.adjunction.homEquiv_naturality_left,
        ← ΓSpec.adjunction.homEquiv_naturality_left]
      exact congrArg (ΓSpec.adjunction.homEquiv _ _) (congrArg Quiver.Hom.op ep)
    have e := congrArg (fun r : Spec (.of L) ⟶ Spec (.of L[X]) =>
      r (IsLocalRing.closedPoint L)) eq
    simp only [Scheme.Hom.comp_apply,p,pointOfClosedPoint_apply] at e
    exact e
  have e : (φ z).op = (φ 0).op :=
    (ΓSpec.adjunction.homEquiv A.left (op (CommRingCat.of L[X]))).injective ge
  have ee : φ z = φ 0 := congrArg Quiver.Hom.unop e
  have ex := congrArg (fun f : CommRingCat.of L[X] ⟶ Γ(A.left, ⊤) => f X) ee
  change eval₂RingHom (exceptionNeroScalars A) z X =
    eval₂RingHom (exceptionNeroScalars A) 0 X at ex
  simpa using ex

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
theorem exceptionNeroEquationSections (A : Over (Spec (CommRingCat.of L)))
    [LocallyOfFiniteType A.hom] [AlgebraicGeometry.IsReduced A.left]
    (V : WeierstrassCurve.Affine L) (x y : Γ(A.left, ⊤))
    (h : ∀ p : Spec (CommRingCat.of L) ⟶ A.left, p ≫ A.hom = 𝟙 _ →
      V.Equation ((Scheme.ΓSpecIso (CommRingCat.of L)).hom (p.appTop x))
        ((Scheme.ΓSpecIso (CommRingCat.of L)).hom (p.appTop y))) :
    V.polynomial.eval₂ (eval₂RingHom (exceptionNeroScalars A) x) y = 0 := by
  apply exceptionNeroSectionZero A
  intro p hp
  let e := Scheme.ΓSpecIso (CommRingCat.of L)
  let f := (p.appTop ≫ e.hom).hom
  have sc : e.inv ≫ A.hom.appTop =
      ((ΓSpec.adjunction.homEquiv A.left (op (CommRingCat.of L))).symm A.hom).unop := by
    have eq := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (X := A.left)
      ((ΓSpec.adjunction.homEquiv A.left (op (CommRingCat.of L))).symm A.hom).unop
    simpa only [Quiver.Hom.op_unop,Equiv.apply_symm_apply] using eq
  have hf (c : L) : f (exceptionNeroScalars A c) = c := by
    have eh : ((ΓSpec.adjunction.homEquiv A.left (op (CommRingCat.of L))).symm
        A.hom).unop ≫ p.appTop ≫ e.hom = 𝟙 _ := by
      rw [← sc,Category.assoc,← Category.assoc A.hom.appTop,
        ← Scheme.Hom.comp_appTop,hp]
      simp
    exact congrArg (fun m : CommRingCat.of L ⟶ CommRingCat.of L => m c) eh
  apply (show Function.Injective e.hom from (ConcreteCategory.bijective_of_isIso e.hom).injective)
  rw [map_zero]
  change f (V.polynomial.eval₂ (eval₂RingHom (exceptionNeroScalars A) x) y) = 0
  simp only [WeierstrassCurve.Affine.polynomial,eval₂_sub,eval₂_add,eval₂_mul,
    eval₂_pow,eval₂_X,eval₂_C]
  change f (y^2 + (C V.a₁ * X + C V.a₃).eval₂ (exceptionNeroScalars A) x * y -
    (X^3 + C V.a₂ * X^2 + C V.a₄ * X + C V.a₆).eval₂ (exceptionNeroScalars A) x) = 0
  simp only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,map_sub,map_add,map_mul,
    map_pow,hf,add_mul,← add_assoc]
  exact (V.equation_iff' _ _).mp (h p hp)

#print axioms exceptionNeroEquationSections
end Q484.Crystal
