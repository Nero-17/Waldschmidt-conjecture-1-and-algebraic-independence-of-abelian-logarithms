import Q484.HeightFull.RankStopActualUniform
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

def RankStopPicSource (L : Type) [Field L] [NumberField L] [Algebra L ℂ] (g₂ g₃ : L) : Prop :=
  ∀ [(markedShort g₂ g₃).IsElliptic] {A : AbelianVariety L}
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e],
    e ≫ projection (Fin 3) L = A.variety.hom →
    Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) →
    letI := markedArchElliptic g₂ g₃
    ∀ u : A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange L).baseChange ℂ).Point,
    (∀ y : A.pointsOver ℂ,
      ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange L).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange L).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j) →
    ∀ x : A.points, x ≠ 0 →
      ∃ (T : Over (Spec (.of L))) (_ : GrpObj T) (_ : IsCommMonObj T)
        (πT : T ⟶ A.variety) (_ : IsMonHom πT), Nonempty (ActionPicBundle πT e x)

theorem rankStopWaveFinishTorPic {L I : Type} [Field L] [NumberField L] [Algebra L ℂ]
    [Fintype I] [LinearOrder I] [Nonempty I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {g₂ g₃ : L} [(markedShort g₂ g₃).IsElliptic] {A : AbelianVariety L}
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp]
    {d : ℕ} (actual : rankStopUniformResult (A:=A) (I:=I) e g₂ g₃ prime Cp d)
    (pic : RankStopPicSource L g₂ g₃) :
    ∀ x : A.points, x ≠ 0 →
      ∃ (T : Over (Spec (.of L))) (_ : GrpObj T) (_ : IsCommMonObj T)
        (πT : T ⟶ A.variety) (_ : IsMonHom πT), Nonempty (ActionPicBundle πT e x) := by
  letI := markedArchElliptic g₂ g₃
  unfold rankStopUniformResult at actual
  obtain ⟨φ₀,inj,sur,compat,E,heE,deg,model,t,c,k,hs,hc,read,family,rest⟩ := actual
  obtain ⟨data,injΛ,period,lat,hor,hX,hζ,projV,u,rep,rest⟩ := rest
  exact pic (A:=A) e he image u rep

#print axioms rankStopWaveFinishTorPic
end Q484.HeightFull
