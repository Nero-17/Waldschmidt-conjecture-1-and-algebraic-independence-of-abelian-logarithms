import Q484.SingleCrystal.ChainRootActualMarksOrder
import Q484.SingleCrystal.ChainRootBettiGround
import Q484.HeightFull.MarkedOriginalOrder
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry Q484.Readout WeierstrassCurve.Affine
open Q484.HeightFull Q484.Height.ComplexFactor Q484.AddSection
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {I K D : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K]
    [Field D] [Algebra K D] [IsGalois K D] [DecidableEq D]
theorem chainRootBettiMarks (W : WeierstrassCurve.Affine K) (M : ManyNodeVectorModel K)
    (b : M.A.pointsOver D ≃+ Point (W.baseChange D))
    (hb : letI := weierstrassAction W D
          ∀ (g : D ≃ₐ[K] D) y, b (g • y) = g • b y)
    (R : I → M.E.points) (m : ℤ) (hm : m ≠ 0)
    (ind : LinearIndependent ℤ (fun i => M.E.project _ (R i))) :
    ∃ ground : M.A.points →+ W.Point, Function.Injective ground ∧
      (∀ y, b (restrictPoints M.A.variety (fieldPointArrow K D) y) =
        abscissaPoint W (algebraMap K D) (ground y)) ∧
      let P := fun i => ground (M.E.project _ (R i))
      let qm := fun (i : I) (j : upperMarks i) => m • M.E.project _ (R j.val)
      let qBase := fun (i : I) (j : upperMarks i) => ground (qm i j)
      LinearIndependent ℤ P ∧ (∀ i j, qBase i j = m • P j.val) ∧
      (∀ i j, b (restrictPoints M.A.variety (fieldPointArrow K D) (qm i j)) =
        abscissaPoint W (algebraMap K D) (qBase i j)) ∧
      (∀ i, addOrderOf (M.E.project _ (R i)) = 0) ∧
      (∀ i, LinearIndependent ℤ (qBase i)) := by
  obtain ⟨ground,inj,cast⟩ := chainRootBettiGround W M.A.variety b hb
  refine ⟨ground,inj,cast,?_⟩
  intro P qm qBase
  have lin : LinearIndependent ℤ P := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha
    apply Fintype.linearIndependent_iff.mp ind
    apply inj
    rw [map_sum,map_zero]
    simpa only [map_zsmul] using ha
  have he (i) (j : upperMarks i) : qBase i j = m • P j.val := by unfold qBase qm P; rw [map_zsmul]
  have free := markedOriginalFree P lin (fun _ => m) (fun _ => hm) qBase he
  exact ⟨lin,he,fun i j => cast (qm i j),
    M.chainRootActualGroundOrder R (fun _ _ => m) qm (fun _ _ => rfl) ground free,free⟩
#print axioms chainRootBettiMarks
end Q484.JointCrystal
