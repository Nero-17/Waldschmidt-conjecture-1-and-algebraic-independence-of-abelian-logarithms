import Q484.HeightFull.N6BostPicWithHall
import Q484.HeightFull.N6SpreadActualUniform
import Q484.HeightFull.RankStopWaveFinishTorPic
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection Q484.Height Q484.Curve
open Q484.Main Q484.Signed Q484.HeightGrid Q484.Crystal Q484.HeightFull.MarkedArchClassical
attribute [local instance] sectionAlgebra Q484.JointCrystal.WindowTorus.group
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 8192

theorem n6PicWithHall {L I : Type} [Field L] [NumberField L] [Algebra L ℂ]
    [Fintype I] [LinearOrder I] [Nonempty I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {g₂ g₃ : L} [(markedShort g₂ g₃).IsElliptic] {A : AbelianVariety L}
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp]
    {d : ℕ} (actual : n6UniformWithHall (A:=A) (I:=I) e g₂ g₃ prime Cp d)
    (pic : RankStopPicSource L g₂ g₃) :
    ∀ x : A.points, x ≠ 0 →
      ∃ (T : Over (Spec (.of L))) (_ : GrpObj T) (_ : IsCommMonObj T)
        (πT : T ⟶ A.variety) (_ : IsMonHom πT), Nonempty (ActionPicBundle πT e x) := by
  letI := markedArchElliptic g₂ g₃
  unfold n6UniformWithHall at actual
  obtain ⟨φ₀,inj,sur,compat,E,heE,deg,model,t,c,k,hs,hc,read,family,rest⟩ := actual
  obtain ⟨data,injΛ,period,lat,hor,hX,hζ,projV,u,rep,rest⟩ := rest
  exact pic (A:=A) e he image u rep

#print axioms n6PicWithHall
end Q484.HeightFull

