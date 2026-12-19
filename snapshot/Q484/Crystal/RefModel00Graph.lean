import Q484.Crystal.RefModel00Opp
import Q484.Crystal.RefModel00Branch
import Q484.Crystal.ExceptionNeroSpecialN7Extend
import Q484.Crystal.LocalReference23
open CategoryTheory Opposite
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
universe u v u' v'
variable {C : Type u} [Category.{v} C] {M : Type u'} [Category.{v'} M]
    {k K : Type} [Field k] [Field K] [Algebra k K]
    (red : M ⥤ C) (crys : Cᵒᵖ ⥤ ModuleCat.{0} K) (dr : Mᵒᵖ ⥤ ModuleCat.{0} k)
    (compare : red.op ⋙ crys ≅ dr ⋙ specialN7Extend k K)
    (Y : C) (P : ModuleCat.{0} k)
    (p : crys.obj (op Y) ≅ (specialN7Extend k K).obj P)
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

def refModel00GraphRed : M ⊕ Discrete Unit ⥤ C :=
  red.sum' ((Functor.const (Discrete Unit)).obj Y)

def refModel00Graph : (refModel00GraphRed red Y).op ⋙ crys ≅
    refModel00Branch dr P ⋙ specialN7Extend k K :=
  refModel00Opp _ _ (fun s => compare.app (op s))
    (fun {_ _} f => compare.hom.naturality f.op) p

theorem refModel00GraphLeft (s : M) :
    (refModel00Graph red crys dr compare Y P p).hom.app (op (.inl s)) =
      compare.hom.app (op s) := rfl

theorem refModel00GraphPoint :
    (refModel00Graph red crys dr compare Y P p).hom.app (op (.inr ⟨()⟩)) = p.hom := rfl

theorem refModel00GraphRead {H R : Type} [AddCommGroup H] [Module K H]
    [AddCommGroup R] [Module K R]
    (yc : crys.obj (op Y) ≃ₗ[K] H)
    (a : (specialN7Extend k K).obj P ≃ₗ[K] R)
    (x : crys.obj (op Y)) :
    localReference23 (refModel00GraphRed red Y) crys
      (refModel00Branch dr P ⋙ specialN7Extend k K)
      (refModel00Graph red crys dr compare Y P p)
      (S₀ := .inr ⟨()⟩) (Iso.refl Y) yc a (yc x) = a (p.hom.hom x) := by
  unfold localReference23
  rw [specialN7ComparisonApply]
  change a (p.hom.hom ((crys.map (𝟙 (op Y))).hom x)) = _
  rw [crys.map_id]
  rfl

#print axioms refModel00GraphLeft
#print axioms refModel00GraphPoint
#print axioms refModel00GraphRead
end
end Q484.Crystal.NeroFirstCopy
