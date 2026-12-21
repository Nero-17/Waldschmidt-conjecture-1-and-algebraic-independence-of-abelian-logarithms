import Q484.Crystal.ExceptionNeroSpecialN7Canonical
import Q484.Crystal.ExceptionNeroSpecialN7PointExt
import Q484.Crystal.ExceptionNeroSpecialN7Functor

open CategoryTheory MonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 2400000
variable {L K H : Type} [Field L] [IsAlgClosed L] [DecidableEq L] [Infinite L]
    [Field K] [AddCommGroup H] [Module K H]
    (F : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    {A : Over (Spec (.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
    [AlgebraicGeometry.IsReduced A.left] [IsSeparated A.hom]
    (x : F.obj (Opposite.op A) ≃ₗ[K] H)
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem specialN7ArrowRead (V : WeierstrassCurve.Affine L) [V.IsElliptic]
    (pt : (T ⟶ A) ≃* Multiplicative V.Point)
    (s : traceEndRing V) (u v : L → L)
    (coords : ∀ a b (h : V.Nonsingular a b), ∃ h',
      s.val (.some a b h) = .some (u a) (v b) h')
    (f : A ⟶ A) (origin : (1 : T ⟶ A) ≫ f = 1)
    (aff : ∀ (q : T ⟶ A) a b (h : V.Nonsingular a b),
      (pt q).toAdd = .some a b h → ∃ h', (pt (q ≫ f)).toAdd = .some (u a) (v b) h')
    (R : Module.End K H) (read : specialN7Read F x x f = R) :
    ∀ c : A ⟶ A, (∀ q : T ⟶ A, (pt (q ≫ c)).toAdd = s.val (pt q).toAdd) →
      specialN7Read F x x c = R := by
  intro c hc
  have inj : Function.Injective (fun p => (pt p).toAdd) := by
    intro p q e
    exact pt.injective (congrArg Multiplicative.ofAdd e)
  have eq : c = f := by
    apply specialN7PointExt
    intro q
    apply inj
    change (pt (q ≫ c)).toAdd = (pt (q ≫ f)).toAdd
    rw [hc]
    cases hp : (pt q).toAdd with
    | zero =>
      have hq : q = 1 := by
        apply inj
        change (pt q).toAdd = (pt 1).toAdd
        rw [hp, map_one] <;> rfl
      rw [hq, origin, map_one]
      exact map_zero _
    | some a b h =>
      obtain ⟨_,he⟩ := coords a b h
      obtain ⟨_,hf⟩ := aff q a b h hp
      exact he.trans hf.symm
  exact eq.symm ▸ read

theorem specialN7ArrowPair [CharP L 3] (W : WeierstrassCurve L) [W.IsElliptic]
    (hW : W = ⟨0,0,0,-1,0⟩) (i : L) (hi : i^2 = -1)
    (pt : (T ⟶ A) ≃* Multiplicative W.toAffine.Point)
    (f g : A ⟶ A) (hf : (1 : T ⟶ A) ≫ f = 1) (hg : (1 : T ⟶ A) ≫ g = 1)
    (af : ∀ (q : T ⟶ A) a b (h : W.toAffine.Nonsingular a b),
      (pt q).toAdd = .some a b h → ∃ h', (pt (q ≫ f)).toAdd = .some (a+1) b h')
    (ag : ∀ (q : T ⟶ A) a b (h : W.toAffine.Nonsingular a b),
      (pt q).toAdd = .some a b h → ∃ h', (pt (q ≫ g)).toAdd = .some (-a) (i*b) h')
    (R S : Module.End K H) (rf : specialN7Read F x x f = R) (rg : specialN7Read F x x g = S) :
    (∀ c : A ⟶ A, (∀ q : T ⟶ A, (pt (q ≫ c)).toAdd =
      (specialN7ZetaEnd W hW).val (pt q).toAdd) → specialN7Read F x x c = R) ∧
    (∀ c : A ⟶ A, (∀ q : T ⟶ A, (pt (q ≫ c)).toAdd =
      (specialN7JEnd W hW i hi).val (pt q).toAdd) → specialN7Read F x x c = S) := by
  obtain ⟨ha,hj⟩ := specialN7EndCoords W hW i hi
  exact ⟨specialN7ArrowRead F x W.toAffine pt _ (· + 1) id ha f hf af R rf,
    specialN7ArrowRead F x W.toAffine pt _ Neg.neg (i * ·) hj g hg ag S rg⟩

#print axioms specialN7ArrowPair
end Q484.Crystal.NeroFirstCopy
