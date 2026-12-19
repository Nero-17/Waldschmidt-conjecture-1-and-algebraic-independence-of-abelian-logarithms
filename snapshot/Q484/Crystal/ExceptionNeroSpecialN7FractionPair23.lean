import Q484.Crystal.ExceptionNeroSourceFraction
import Q484.Crystal.ExceptionNeroSectionPoint

open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial WeierstrassCurve.Affine
namespace Q484.Crystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem exceptionNeroFractionPair23 {L : Type} [Field L] [IsAlgClosed L]
    (A : Over (Spec (.of L))) [LocallyOfFiniteType A.hom] [AlgebraicGeometry.IsReduced A.left]
    (V W : WeierstrassCurve.Affine L) (t : (fieldSource L ⟶ A) → V.Point)
    (S : Bool → Γ(A.left, ⊤))
    (hS : ∀ (y : fieldSource L ⟶ A) (b : Bool),
      (Scheme.ΓSpecIso (.of L)).hom (y.left.appTop (S b)) = affineCoords V (t y) b)
    (P Q : Bool → MvPolynomial Bool L)
    (hQ : ∀ y b, eval (affineCoords V (t y)) (Q b) ≠ 0)
    (hy : ∀ y, ∃ z : W.Point, z ≠ 0 ∧ ∀ b,
      eval (affineCoords V (t y)) (P b) / eval (affineCoords V (t y)) (Q b) =
        affineCoords W z b) :
    ∃ f : A ⟶ Over.mk (Spec.algebraMap L W.CoordinateRing),
      ∀ (y : fieldSource L ⟶ A) (b : Bool),
        ((Scheme.ΓSpecIso (.of W.CoordinateRing)).inv ≫
          (y.left ≫ f.left).appTop ≫ (Scheme.ΓSpecIso (.of L)).hom)
          (traceRingCoords W b) =
        eval (affineCoords V (t y)) (P b) / eval (affineCoords V (t y)) (Q b) := by
  choose s hs using fun b => exceptionNeroSourceFraction A V t S hS (P b) (Q b)
    (fun y => hQ y b)
  have eqn (p : Spec (CommRingCat.of L) ⟶ A.left) (hp : p ≫ A.hom = 𝟙 _) :
      W.Equation ((Scheme.ΓSpecIso (.of L)).hom (p.appTop (s false)))
        ((Scheme.ΓSpecIso (.of L)).hom (p.appTop (s true))) := by
    let y : fieldSource L ⟶ A := Over.homMk p hp
    obtain ⟨z,hz,h⟩ := hy y
    have e (b : Bool) : (Scheme.ΓSpecIso (.of L)).hom (p.appTop (s b)) =
        affineCoords W z b := (hs b y).trans (h b)
    rw [e false, e true]
    cases z with
    | zero => exact (hz rfl).elim
    | some x w hw => exact hw.1
  obtain ⟨f,hf⟩ := exceptionNeroSectionPoint A W (s false) (s true) eqn
  refine ⟨f, fun y b => ?_⟩
  cases b with
  | false => exact (hf y.left).1.trans (hs false y)
  | true => exact (hf y.left).2.trans (hs true y)

#print axioms exceptionNeroFractionPair23
end Q484.Crystal
