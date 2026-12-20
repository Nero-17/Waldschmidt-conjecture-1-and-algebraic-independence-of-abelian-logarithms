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
open Q484.HeightGrid
theorem rankArchGeneratedPlaneMap {F : Type} [Field F] [CharZero F] [Algebra L F] (E : VectorExtension A)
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
    (Λ : PeriodPair) (ex : data.X = Λ.weierstrassP) (ey : data.Y = Λ.derivWeierstrassP)
    (τ : F →ₐ[L] ℂ) :
    SlopeDisc data.S data.U₀ Λ.weierstrassP Λ.derivWeierstrassP data.ζ ⊤ ∧
    (∀ w, data.S w = 0 → deriv data.S w ≠ 0) ∧
    ∃ u₀ : ℂ →+ (((markedShort g₂ g₃).baseChange F).map τ.toRingHom).Point,
      (∀ w, data.S w ≠ 0 → ∃ he, u₀ w = WeierstrassCurve.Affine.Point.some
        (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he) ∧
      (∀ w, data.S w = 0 → u₀ w = 0) ∧ Function.Surjective u₀ := by
  letI : Algebra F ℂ := τ.toRingHom.toAlgebra
  letI : IsScalarTower L F ℂ := IsScalarTower.of_algebraMap_eq (fun x => (τ.commutes x).symm)
  have hcurve : (((markedShort g₂ g₃).baseChange F).map τ.toRingHom).toAffine =
      markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃) :=
    markedComplexCurve (F:=F) g₂ g₃
  rw [← ex,← ey]
  refine ⟨data.disc,data.h.simple,?_⟩
  rw [hcurve]
  let move := markedTransport (markedComplexCurve (F:=L) g₂ g₃)
  let proj := move.toAddMonoidHom.comp (u.toAddMonoidHom.comp data.projC)
  refine ⟨proj,markedArchProjected E e s c g₂ g₃ data u rep,?_,?_⟩
  · intro w hw
    change move (u (data.projC w)) = 0
    rw [(data.hz w).mp hw,map_zero,map_zero]
  · exact move.surjective.comp (u.surjective.comp data.onto)

#print axioms rankArchGeneratedPlaneMap
end Q484.HeightFull
