import Q484.Crystal.ExceptionNeroFractionSection
import Q484.Crystal.TraceOpenMorphism

open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial
namespace Q484.Crystal

private theorem sourceFractionValue {L R : Type} [Field L] [CommRing R]
    (i : L →+* R) (v : R →+* L) (S : Bool → R) (a : Bool → L)
    (hc : ∀ c, v (i c) = c) (hv : ∀ b, v (S b) = a b) (P : MvPolynomial Bool L) :
    v (eval₂Hom i S P) = eval a P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [eval₂Hom_C,hc,eval_C]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p b hp => simp only [map_mul,hp,eval₂Hom_X',hv,eval_X]

set_option backward.isDefEq.respectTransparency false in
theorem exceptionNeroSourceFraction {L : Type} [Field L] [IsAlgClosed L]
    (A : Over (Spec (.of L))) [LocallyOfFiniteType A.hom]
    (V : WeierstrassCurve.Affine L) (t : (fieldSource L ⟶ A) → V.Point)
    (S : Bool → Γ(A.left, ⊤))
    (hS : ∀ (y : fieldSource L ⟶ A) (b : Bool),
      (Scheme.ΓSpecIso (.of L)).hom (y.left.appTop (S b)) = affineCoords V (t y) b)
    (P Q : MvPolynomial Bool L) (hQ : ∀ y, eval (affineCoords V (t y)) Q ≠ 0) :
    ∃ f : Γ(A.left, ⊤), ∀ y : fieldSource L ⟶ A,
      (Scheme.ΓSpecIso (.of L)).hom (y.left.appTop f) =
        eval (affineCoords V (t y)) P / eval (affineCoords V (t y)) Q := by
  let e := Scheme.ΓSpecIso (CommRingCat.of L)
  let i := (e.inv ≫ A.hom.appTop).hom
  let s := eval₂Hom i S
  have value (y : fieldSource L ⟶ A) (R : MvPolynomial Bool L) :
      (Scheme.ΓSpecIso (.of L)).hom (y.left.appTop (s R)) =
        eval (affineCoords V (t y)) R := by
    let v := (y.left.appTop ≫ e.hom).hom
    have hi : (e.inv ≫ A.hom.appTop) ≫ y.left.appTop ≫ e.hom = 𝟙 _ := by
      have hy : y.left ≫ A.hom = 𝟙 _ := y.w
      rw [Category.assoc, ← Category.assoc A.hom.appTop,
        ← Scheme.Hom.comp_appTop, hy]
      simp
    have hc (c : L) : v (i c) = c := ConcreteCategory.congr_hom hi c
    have hv (b : Bool) : v (S b) = affineCoords V (t y) b := hS y b
    exact sourceFractionValue (L := L) (R := Γ(A.left, ⊤)) i v S
      (affineCoords V (t y)) hc hv R
  obtain ⟨f,hf⟩ := exceptionNeroFractionSection A (s P) (s Q)
    (fun y => (value y Q).symm ▸ hQ y)
  refine ⟨f, fun y => ?_⟩
  rw [hf y,value y P,value y Q]

#print axioms exceptionNeroSourceFraction
end Q484.Crystal
