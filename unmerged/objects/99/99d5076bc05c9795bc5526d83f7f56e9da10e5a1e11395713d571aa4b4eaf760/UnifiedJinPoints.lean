import Q484.JointCrystal.Entry75JinGround
import Q484.Curve.ModelFixedPoints

namespace Q484.JointCrystal
open Q484.Height Q484.Geometry Q484.Curve WeierstrassCurve.Affine
open CategoryTheory AlgebraicGeometry Q484.Readout
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [IsGalois K L]
    [IsAlgClosed L] [DecidableEq K] [DecidableEq L]

theorem windowGroundEquiv (W : WeierstrassCurve.Affine K) (A : AbelianVariety K)
    (b : A.pointsOver L ≃+ Point (W.baseChange L))
    (hb : letI := weierstrassAction W L
          ∀ (g : L ≃ₐ[K] L) y, b (g • y) = g • b y) :
    ∃ e : A.points ≃+ W.Point, ∀ y, b (A.extend L y) =
      abscissaPoint W (algebraMap K L) (e y) := by
  obtain ⟨f,hf,he⟩ := chainRootBettiGround W A.variety b hb
  letI := weierstrassAction W L
  have surj : Function.Surjective f := by
    intro P
    let x := abscissaPoint W (algebraMap K L) P
    have fixed : ∀ g : L ≃ₐ[K] L, g • b.symm x = b.symm x := by
      intro g
      apply b.injective
      rw [hb, b.apply_symm_apply]
      exact weierstrassBasePoint_fixed W L P g
    obtain ⟨y,hy⟩ := fieldPointFixed A (b.symm x) fixed
    refine ⟨y,abscissaPoint_injective W (algebraMap K L) ?_⟩
    refine (he y).symm.trans ?_
    exact (congrArg b hy).trans (b.apply_symm_apply x)
  let e : A.points ≃+ W.Point := { Equiv.ofBijective (fun x : A.points => f x) ⟨hf,surj⟩ with
    map_add' := fun x y => f.map_add x y }
  exact ⟨e,he⟩

#print axioms windowGroundEquiv
end Q484.JointCrystal

