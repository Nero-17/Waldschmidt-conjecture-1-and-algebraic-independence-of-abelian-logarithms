import Q484.HeightComplex.RankArchTowerSelected
import Q484.HeightFull.MarkedArchAffine
import Q484.HeightFull.MarkedArchInclInj
import Q484.HeightFull.MarkedArchSigma
import Q484.HeightFull.MarkedArchClassical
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

noncomputable def rankArchGeneratedSigma (τ : F →ₐ[L] ℂ)
    (lg : Point ((markedShort g₂ g₃).baseChange F) → ℂ)
    (law : ∀ a, model.projC (lg a) = restrictPoints A.variety (changeArrow τ) (φ.symm a)) :
    MarkedArchSigmaData τ.toRingHom (algebraMap L F g₂)
      (fun b => markedX b) (fun b => markedY b) model.S lg := by
  have xy := markedArchAffineXY e g₂ g₃ φ.toAddMonoidHom φ.injective compat τ
    model.projC model.X model.Y model.chart
  have hxy (a) (z : ℂ) (he : model.projC z = restrictPoints A.variety (changeArrow τ) (φ.symm a))
      (ha : a ≠ 0) : τ (markedX a) = model.X z ∧ τ (markedY a) = model.Y z := by
    have h := xy (φ.symm a) z he ((map_ne_zero_iff _ φ.symm.injective).mpr ha)
    change τ (markedX (φ (φ.symm a))) = model.X z ∧ τ (markedY (φ (φ.symm a))) = model.Y z at h
    rwa [φ.apply_symm_apply] at h
  exact {
    C := A.pointsOver ℂ
    A := model.U₀
    X := model.X
    Y := model.Y
    ζ := model.ζ
    disc := model.disc
    emb := (restrictPoints A.variety (changeArrow τ)).comp φ.symm.toAddMonoidHom
    proj := model.projC
    Λ := model.Λ
    quasi := model.quasi
    periods := model.h
    exactness := model.exactness
    law := law
    nz := by
      intro a z he ha hz
      exact ((map_ne_zero_iff _ (markedArchInclInj A τ)).mpr
        ((map_ne_zero_iff _ φ.symm.injective).mpr ha)) (he.symm.trans ((model.hz z).mp hz))
    hp := fun a z he ha => (hxy a z he ha).1
    hy := fun a z he ha => (hxy a z he ha).2
    ode := by
      intro z hz
      rw [show τ.toRingHom (algebraMap L F g₂) = algebraMap L ℂ g₂ from τ.commutes g₂]
      exact model.ode z hz }

include compat in
theorem rankArchGeneratedLogLaw [Algebra F ℂ] [IsScalarTower L F ℂ]
    [(((markedShort g₂ g₃).baseChange L).baseChange ℂ).toAffine.IsElliptic]
    (u : A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange L).baseChange ℂ).Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange L).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange L).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (lg : Point ((markedShort g₂ g₃).baseChange F) → ℂ) :
    let moveL := markedTransport (markedComplexCurve (F:=L) g₂ g₃)
    let proj := moveL.toAddMonoidHom.comp (u.toAddMonoidHom.comp model.projC)
    let move := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj
    (∀ a, uni (lg a) = complexPointEmbedding (markedShort g₂ g₃) F a) →
    ∀ a, model.projC (lg a) =
      restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom L F ℂ)) (φ.symm a) := by
  intro moveL proj move uni lawF a
  have h := rankArchTowerPsi e g₂ g₃ u rep φ.toAddMonoidHom φ.injective compat (φ.symm a)
  change u.symm (moveL.symm (move (complexPointEmbedding (markedShort g₂ g₃) F (φ (φ.symm a))))) = _ at h
  rw [φ.apply_symm_apply] at h
  refine Eq.trans ?_ h
  apply u.eq_symm_apply.mpr
  apply moveL.eq_symm_apply.mpr
  exact move.symm_apply_eq.mp (lawF a)

#print axioms rankArchGeneratedSigma
#print axioms rankArchGeneratedLogLaw
end Q484.HeightFull
