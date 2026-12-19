import Q484.Crystal.ExceptionNeroFirstCMPlaceModel
import Q484.Crystal.ExceptionNeroSpecialN7Extend

open CategoryTheory IsLocalRing
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C]
    {F L K : Type} [Field F] [Field L] [Field K] [Algebra F L] [CharZero K]
    (BV : ValuationSubring L) [CharP (ResidueField BV) 3]
    (σ : F →+* K) (lift : L →+* K) (hlift : ∀ a, lift (algebraMap F L a) = σ a)
    (w : F) (hw : w^2 = -3)
    (special : WeierstrassCurve.Affine (ResidueField BV) → C)

def refModel00VertexRed :
    Discrete {W : WeierstrassCurve.Affine BV // W.IsElliptic} ⥤ C :=
  Discrete.functor (fun W => special (W.val.map (residue BV)))

include hlift hw in
theorem refModel00Vertex :
    let ζ := σ ((-w-1)/2)
    ∃ t : BV, ∃ h : (firstCMCurve t).IsElliptic,
      let S := Discrete.mk (⟨firstCMCurve t,h⟩ : {W : WeierstrassCurve.Affine BV // W.IsElliptic})
      lift (t : L) = ζ ∧ (firstCMCurve t).Δ = 16 ∧
      (∀ X : BV, residue BV (t^2 * (X+1)) = residue BV X + 1) ∧
      S.as.val.map (lift.comp BV.toSubring.subtype) = firstCMCurve ζ ∧
      (refModel00VertexRed BV special).obj S = special ⟨0,0,0,-1,0⟩ := by
  intro ζ
  obtain ⟨_,_,t,ht,hd,h,gen,sp,shift⟩ := firstCMPlaceModel BV σ lift hlift w hw
  exact ⟨t,h,ht,hd,shift,gen,congrArg special sp⟩

#print axioms refModel00Vertex
end
end Q484.Crystal.NeroFirstCopy
