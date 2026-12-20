import Q484.Rank.PowerExistence
import Q484.Projection.Integral
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

theorem actualAffineCoordinateProduct {K : Type} [Field K] (A : AbelianVariety K) :
    IsIntegral (A.variety ⊗ A.variety).left := by
  let X := A.variety ⊗ A.variety
  let π : Bool → (X ⟶ A.variety) := fun i => if i then fst _ _ else snd _ _
  let fan := Fan.mk (f := fun _ : Bool => A.variety) X π
  have h : Nonempty (IsLimit fan) := by
    refine ⟨{ lift := fun c => lift (c.π.app ⟨true⟩) (c.π.app ⟨false⟩)
              fac := ?_
              uniq := ?_ }⟩
    · rintro c ⟨b⟩
      change lift (c.π.app ⟨true⟩) (c.π.app ⟨false⟩) ≫ π b = _
      cases b <;> simp [π]
    · intro c m hm
      apply CartesianMonoidalCategory.hom_ext
      · exact (show m ≫ fst _ _ = c.π.app ⟨true⟩ from hm ⟨true⟩).trans
          (by simp)
      · exact (show m ≫ snd _ _ = c.π.app ⟨false⟩ from hm ⟨false⟩).trans
          (by simp)
  obtain ⟨lim⟩ := h
  letI := Q484.Rank.powerSmooth A X π lim
  let B : AbelianVariety K :=
    { variety := X
      smooth := Q484.Rank.powerSmooth A X π lim
      proper := Q484.Rank.powerProper A X π lim
      connected := Q484.Rank.powerConnected A X π lim }
  exact Q484.Projection.abelian_integral B

#print axioms actualAffineCoordinateProduct
end Q484.HeightFull
