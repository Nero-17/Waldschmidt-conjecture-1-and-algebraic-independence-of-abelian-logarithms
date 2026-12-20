import Q484.HeightFull.RankArchGeneratedSigma
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open WeierstrassCurve.Affine Q484.Crystal Q484.Height Q484.Height.MarkedUnit
open Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]
    [Algebra L ℂ] {A : AbelianVariety L}

attribute [local instance] sectionAlgebra
open Q484.HeightComplex Q484.Main Q484.Curve
variable (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ g₃ : L) (model : MarkedArchClassical E e s c g₂)
    (φ : A.pointsOver F ≃+ Point ((markedShort g₂ g₃).baseChange F))
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])

include compat in
theorem rankArchGeneratedSiteLaw [Algebra F ℂ] [IsScalarTower L F ℂ]
    [(((markedShort g₂ g₃).baseChange L).baseChange ℂ).toAffine.IsElliptic]
    (u : A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange L).baseChange ℂ).Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange L).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange L).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (logF : Point ((markedShort g₂ g₃).baseChange ℂ) → ℂ) :
    let moveL := markedTransport (markedComplexCurve (F:=L) g₂ g₃)
    let moveC := markedTransport (vectorGridShort (L:=ℂ) g₂ g₃)
    let move := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let aff := u.trans (moveL.trans moveC.symm)
    let ψ := moveC.trans move.symm
    (∀ a, aff (model.projC (logF a)) = a) →
    ∀ a, model.projC (logF (ψ.symm (complexPointEmbedding (markedShort g₂ g₃) F a))) =
      restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom L F ℂ)) (φ.symm a) := by
  intro moveL moveC move aff ψ hzero a
  have h := rankArchTowerPsi e g₂ g₃ u rep φ.toAddMonoidHom φ.injective compat (φ.symm a)
  change u.symm (moveL.symm (move (complexPointEmbedding (markedShort g₂ g₃) F (φ (φ.symm a))))) = _ at h
  rw [φ.apply_symm_apply] at h
  refine Eq.trans ?_ h
  apply aff.injective
  rw [hzero]
  change moveC.symm (move (complexPointEmbedding (markedShort g₂ g₃) F a)) =
    moveC.symm (moveL (u (u.symm (moveL.symm (move (complexPointEmbedding (markedShort g₂ g₃) F a))))))
  rw [u.apply_symm_apply,moveL.apply_symm_apply]

#print axioms rankArchGeneratedSiteLaw
end Q484.HeightFull
