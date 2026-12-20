import Q484.HeightFull.MarkedArchProjected
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {L : Type} [Field L] [Algebra L ℂ] {A : AbelianVariety L}

variable [NumberField L]
theorem rankArchGeneratedPlaneComplex (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ g₃ : L) (data : MarkedArchClassical E e s c g₂)
    [(((markedShort g₂ g₃).baseChange L).baseChange ℂ).IsElliptic]
    (u : A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange L).baseChange ℂ).Point)
    (rep : ∀ y : A.pointsOver ℂ,
      ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange L).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange L).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (Λ : PeriodPair) (ex : data.X = Λ.weierstrassP) (ey : data.Y = Λ.derivWeierstrassP) :
    ∃ (C₀ : WeierstrassCurve.Affine ℂ) (u₀ : ℂ →+ C₀.Point),
      (∀ w, data.S w ≠ 0 → ∃ he, u₀ w = WeierstrassCurve.Affine.Point.some
        (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he) ∧
      C₀.a₁ = 0 ∧ C₀.a₂ = 0 ∧ C₀.a₃ = 0 := by
  let proj := (markedTransport (markedComplexCurve (F:=L) g₂ g₃)).toAddMonoidHom.comp
    (u.toAddMonoidHom.comp data.projC)
  refine ⟨markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃),proj,?_,rfl,rfl,rfl⟩
  rw [← ex,← ey]
  exact markedArchProjected E e s c g₂ g₃ data u rep

#print axioms rankArchGeneratedPlaneComplex
end Q484.HeightFull
