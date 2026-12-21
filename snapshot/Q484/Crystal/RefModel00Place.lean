import Q484.Crystal.ExceptionNeroFirstCMPlaceModel
import Q484.Crystal.LocalReference23

open CategoryTheory IsLocalRing
namespace Q484.Crystal.NeroFirstCopy
universe u v u' v'
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true

theorem refModel00Place {C : Type u} [Category.{v} C] {M : Type u'} [Category.{v'} M]
    {F L K : Type} [Field F] [Field L] [Field K] [Algebra F L] [CharZero K]
    (BV : ValuationSubring L) [CharP (ResidueField BV) 3]
    (σ : F →+* K) (lift : L →+* K) (hlift : ∀ a, lift (algebraMap F L a) = σ a)
    (w : F) (hw : w^2 = -3)
    (red : M ⥤ C) (dR : Mᵒᵖ ⥤ ModuleCat.{0} K)
    (special : WeierstrassCurve.Affine (ResidueField BV) → C)
    (model : ∀ W : WeierstrassCurve.Affine BV, W.IsElliptic → M)
    (fiber : ∀ W h, red.obj (model W h) ≅ special (W.map (residue BV)))
    (chart : ∀ (W : WeierstrassCurve.Affine BV) h (E : WeierstrassCurve.Affine K),
      W.map (lift.comp BV.toSubring.subtype) = E →
      dR.obj (Opposite.op (model W h)) ≃ₗ[K]
        (curveCech K E.CoordinateRing (pdInfinityRing E) (pdAffineIntersection E)).homology)
    {Y : C} (mark : special ⟨0,0,0,-1,0⟩ ≅ Y) :
    let ζ := σ ((-w-1)/2)
    let E := firstCMCurve ζ
    ∃ t : BV, ∃ h : (firstCMCurve t).IsElliptic,
      lift (t : L) = ζ ∧ (firstCMCurve t).Δ = 16 ∧
      (∀ X : BV, residue BV (t^2 * (X+1)) = residue BV X + 1) ∧
      Nonempty ((red.obj (model (firstCMCurve t) h) ≅ Y) ×
        (dR.obj (Opposite.op (model (firstCMCurve t) h)) ≃ₗ[K]
          (curveCech K E.CoordinateRing (pdInfinityRing E) (pdAffineIntersection E)).homology)) := by
  intro ζ E
  obtain ⟨_,_,t,ht,hd,h,gen,sp,shift⟩ := firstCMPlaceModel BV σ lift hlift w hw
  have mf := fiber (firstCMCurve t) h
  rw [sp] at mf
  have af := chart (firstCMCurve t) h E gen
  exact ⟨t,h,ht,hd,shift,⟨mf.trans mark,af⟩⟩

#print axioms refModel00Place
end Q484.Crystal.NeroFirstCopy
