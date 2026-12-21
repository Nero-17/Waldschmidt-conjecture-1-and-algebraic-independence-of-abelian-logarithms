import Q484.SignedFull.SingleTowerBasis83
namespace Q484.JointCrystal
open Q484.HeightGrid Q484.Height Q484.Height.MarkedProjection Q484.Upper
open Q484.Local Q484.Division WeierstrassCurve.Affine Q484.Crystal
open Q484.Smooth Q484.AddChange Q484.Mixed Q484.Signed.Direct Q484.Readout
open Q484.CrystalFull Q484.Height.ComplexFactor Q484.Height.SigmaPeriods
open Q484.Geometry Q484.MovingCompare Q484.HeightFull Q484.PositiveSection
open Q484.Height.MarkedUnit
open scoped Classical

theorem rank61SingleDiagonal {I K F B D : Type} [LinearOrder I]
    [Field K] [Field F] [Algebra K F] (W : WeierstrassCurve.Affine K)
    (φ : B → Point (W.baseChange F)) (orig : I → B)
    (mark : ∀ i : I, upperMarks i → B)
    (eq : ∀ i j, mark i j = orig j.val)
    (u t : ∀ i : I, upperMarks i → K)
    (hu : ∀ i j, markedX (φ (mark i j)) = algebraMap K F (u i j))
    (ht : ∀ i j, markedY (φ (mark i j)) = algebraMap K F (t i j))
    (P : I → B) (disk : Point (W.baseChange F) → D) (inj : Function.Injective disk)
    (same : ∀ i, disk (φ (P i)) = disk (φ (orig i))) :
    let c := fun i => (gridAffineX W (φ (orig i)))⁻¹
    let tfield := fun i => t i ⟨i,le_rfl⟩
    (∀ i, c i = (markedX (φ (P i)))⁻¹) ∧
    (∀ i, (algebraMap K F ∘ tfield) i = markedY (φ (P i))) ∧
    ∀ i, c i = algebraMap K F ((u i ⟨i,le_rfl⟩)⁻¹) := by
  intro c tfield
  have hx (x : Point (W.baseChange F)) : gridAffineX W x = markedX x := by
    cases x <;> rfl
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [inj (same i)]
    exact congrArg Inv.inv (hx _)
  · have h := ht i ⟨i,le_rfl⟩
    rw [eq] at h
    rw [inj (same i)]
    exact h.symm
  · have h := hu i ⟨i,le_rfl⟩
    rw [eq] at h
    unfold c
    rw [hx,map_inv₀]
    exact congrArg Inv.inv h
#print axioms rank61SingleDiagonal
end Q484.JointCrystal
