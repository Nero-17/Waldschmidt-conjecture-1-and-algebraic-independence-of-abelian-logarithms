import Q484.HeightFull.MarkedArchClassical
import Q484.HeightFull.MarkedComplexEmbed
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {L F : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}
    [Field F] [CharZero F] [Algebra L F] [Algebra F ℂ] [IsScalarTower L F ℂ]

theorem markedArchUniChart (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (degE : E.degree = 1) (c : Fin E.degree → L) (k : Fin E.degree)
    (g₂ g₃ : L) (data : MarkedArchClassical E e s (c k) g₂)
    (u : A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange L).baseChange ℂ).Point) :
    let moveL := markedTransport (markedComplexCurve (F:=L) g₂ g₃)
    let proj := moveL.toAddMonoidHom.comp (u.toAddMonoidHom.comp data.projC)
    let moveF := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let uni := moveF.symm.toAddMonoidHom.comp proj
    let ψ₀ := moveF.trans (moveL.symm.trans u.symm)
    (∀ z, ψ₀ (uni z) = data.projC z) ∧
    (∀ a b, uni a ≠ 0 → data.expV (a,b + data.ζ a) =
      vectorLocalAtZero E e s (ψ₀ (uni a)) + vectorPairMap E (algebraMap L ℂ) c b) := by
  intro moveL proj moveF uni ψ₀
  have h (z) : ψ₀ (uni z) = data.projC z := by
    change u.symm (moveL.symm (moveF (moveF.symm (moveL (u (data.projC z)))))) = _
    rw [moveF.apply_symm_apply,moveL.symm_apply_apply,u.symm_apply_apply]
  refine ⟨h, fun a b ha => ?_⟩
  have hn : data.projC a ≠ 0 := by
    rw [← h a]
    exact (map_ne_zero_iff ψ₀ ψ₀.injective).mpr ha
  have hc : (fun _ : Fin E.degree => c k) = c := by
    funext i
    exact congrArg c (Fin.ext (by omega))
  rw [h a]
  exact (data.ch a b hn).trans (congrArg
    (fun d => vectorLocalAtZero E e s (data.projC a) + vectorPairMap E (algebraMap L ℂ) d b) hc)

#print axioms markedArchUniChart
end Q484.HeightFull
