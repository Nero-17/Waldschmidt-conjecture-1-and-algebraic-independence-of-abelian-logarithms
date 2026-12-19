import Q484.Crystal.ExceptionNeroSpecialN7ChartPoint
import Q484.Crystal.ExceptionNeroSpecialN7Square
import Q484.Crystal.ExceptionNeroSpecialN7Canonical

open CategoryTheory MonoidalCategory MonObj AlgebraicGeometry MulOpposite
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
variable {L K H D : Type} [Field L] [IsAlgClosed L] [DecidableEq L] [Infinite L]
    [Field K] [AddCommGroup H] [Module K H] [Ring D]
    {A : Over (Spec (.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
    [AlgebraicGeometry.IsReduced A.left] [IsSeparated A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

private theorem specialN7WitnessMon (V : WeierstrassCurve.Affine L) [V.IsElliptic]
    (pt : (T ⟶ A) ≃* Multiplicative V.Point)
    (s : traceEndRing V) (f : A ⟶ A)
    (hf : ∀ q : T ⟶ A, (pt (q ≫ f)).toAdd = s.val (pt q).toAdd) :
    IsMonHom f ∧ (1 : T ⟶ A) ≫ f = 1 := by
  letI := specialN7Square A
  letI := specialN7SquareFinite A
  have inj : Function.Injective (fun q => (pt q).toAdd) := by
    intro q r e
    exact pt.injective (congrArg Multiplicative.ofAdd e)
  have h1 : (1 : T ⟶ A) ≫ f = 1 := by
    apply inj
    change (pt ((1 : T ⟶ A) ≫ f)).toAdd = (pt 1).toAdd
    rw [hf, map_one]
    exact map_zero _
  let r : (T ⟶ A) →* (T ⟶ A) :=
    { toFun := fun q => q ≫ f
      map_one' := h1
      map_mul' := by
        intro q t
        apply inj
        change (pt ((q * t) ≫ f)).toAdd = (pt ((q ≫ f) * (t ≫ f))).toAdd
        rw [hf, map_mul pt, map_mul pt]
        change s.val ((pt q).toAdd + (pt t).toAdd) =
          (pt (q ≫ f)).toAdd + (pt (t ≫ f)).toAdd
        rw [hf, hf, map_add] }
  exact ⟨specialN7PointMon A f r (fun _ => rfl), h1⟩

theorem specialN7ArrowWitness [CharP L 3]
    (F : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    (x : F.obj (Opposite.op A) ≃ₗ[K] H)
    (W : WeierstrassCurve L) [W.IsElliptic] (hW : W = ⟨0,0,0,-1,0⟩)
    (i : L) (hi : i^2 = -1) (pt : (T ⟶ A) ≃* Multiplicative W.toAffine.Point)
    (p : Dᵐᵒᵖ →+* Module.End K H) (inclD : traceEndRing W.toAffine →+* D)
    (geo : ∀ s : traceEndRing W.toAffine, ∃ c : A ⟶ A,
      (∀ q : T ⟶ A, (pt (q ≫ c)).toAdd = s.val (pt q).toAdd) ∧
      specialN7Read F x x c = p (op (inclD s))) :
    ∃ f g : A ⟶ A, IsMonHom f ∧ IsMonHom g ∧
      (1 : T ⟶ A) ≫ f = 1 ∧ (1 : T ⟶ A) ≫ g = 1 ∧
      (∀ (q : T ⟶ A) a b (h : W.toAffine.Nonsingular a b),
        (pt q).toAdd = .some a b h → ∃ h', (pt (q ≫ f)).toAdd = .some (a+1) b h') ∧
      (∀ (q : T ⟶ A) a b (h : W.toAffine.Nonsingular a b),
        (pt q).toAdd = .some a b h → ∃ h', (pt (q ≫ g)).toAdd = .some (-a) (i*b) h') ∧
      specialN7Read F x x f = p (op (inclD (specialN7ZetaEnd W hW))) ∧
      specialN7Read F x x g = p (op (inclD (specialN7JEnd W hW i hi))) := by
  obtain ⟨f,hf,rf⟩ := geo (specialN7ZetaEnd W hW)
  obtain ⟨g,hg,rg⟩ := geo (specialN7JEnd W hW i hi)
  obtain ⟨mf,of'⟩ := specialN7WitnessMon W.toAffine pt _ f hf
  obtain ⟨mg,og⟩ := specialN7WitnessMon W.toAffine pt _ g hg
  obtain ⟨af,ag⟩ := specialN7EndCoords W hW i hi
  refine ⟨f,g,mf,mg,of',og,?_,?_,rf,rg⟩
  · intro q a b h e
    rw [hf,e]
    exact af a b h
  · intro q a b h e
    rw [hg,e]
    exact ag a b h

#print axioms specialN7ArrowWitness
end Q484.Crystal.NeroFirstCopy
