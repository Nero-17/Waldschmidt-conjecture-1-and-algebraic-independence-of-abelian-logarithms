import Q484.HeightFull.MarkedOrbitAffine
import Q484.HeightFull.MarkedArchPsi
import Q484.HeightFull.MarkedArchUniChart
import Q484.HeightComplex.MarkedSelfArchCoords
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
open Q484.Height Q484.HeightGrid Q484.Main Q484.Curve WeierstrassCurve.Affine
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]
    [Algebra L ℂ] [Algebra F ℂ] [IsScalarTower L F ℂ] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ g₃ : L) (data : MarkedArchClassical E e s c g₂)
    [(((markedShort g₂ g₃).baseChange L).baseChange ℂ).IsElliptic]
    (u : A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange L).baseChange ℂ).Point)
    (rep : ∀ y : A.pointsOver ℂ,
      ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange L).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange L).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
include rep in
theorem markedOrbitCommonChart
    (period : PeriodPair) (lat : ∀ z, data.S z = 0 ↔ z ∈ period.lattice)
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1]) :
    let moveL := markedTransport (markedComplexCurve (F:=L) g₂ g₃)
    let proj := moveL.toAddMonoidHom.comp (u.toAddMonoidHom.comp data.projC)
    let moveF := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let uni := moveF.symm.toAddMonoidHom.comp proj
    (data.projC 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U L 2 ∧
    (∃ mem : ∀ z ∉ period.lattice, (data.projC z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U L 2,
      ∀ z (hn : z ∉ period.lattice), pivotRatios e 2 (data.projC z) (mem z hn) = ![data.X z,data.Y z/2,1]) ∧
    ∀ (v : A.pointsOver F) z,
      data.projC z = restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom L F ℂ)) v →
      complexPointEmbedding (markedShort g₂ g₃) F (aff v) = uni z := by
  intro moveL proj moveF uni
  refine ⟨?_,?_,?_⟩
  · obtain ⟨h₀,p₀⟩ := markedSelfArchCoords e u rep data.projC
    intro hm
    have hn := (affineCoord_ne (L := ℂ) (K := L) (I := Fin 3)
      ((data.projC 0).toMul.left ≫ e) 1 h₀ 2).mpr hm
    exact hn (congrFun p₀ 2)
  · choose mem eq using fun z (hn : z ∉ period.lattice) =>
      data.chart z (fun h => hn ((lat z).mp ((data.hz z).mpr h)))
    exact ⟨mem,eq⟩
  · intro v z hz
    have h := markedArchPsi e g₂ g₃ u rep aff inj compat v
    apply (moveF.trans (moveL.symm.trans u.symm)).injective
    refine h.trans (hz.symm.trans ?_)
    change data.projC z = u.symm (moveL.symm (moveF (moveF.symm (moveL (u (data.projC z))))))
    rw [moveF.apply_symm_apply,moveL.symm_apply_apply,u.symm_apply_apply]

#print axioms markedOrbitCommonChart
end Q484.HeightFull
