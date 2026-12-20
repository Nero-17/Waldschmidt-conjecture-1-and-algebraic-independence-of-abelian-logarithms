import Q484.HeightFull.MarkedArchUniRealize
import Q484.SingleCrystal.ChainWindowDescend
import Q484.SingleCrystal.ChainWindowChart
namespace Q484.HeightFull.MarkedArchClassical
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection Q484.Height
open scoped CategoryTheory.MonObj Classical
variable {L I : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)
    {J : I → Type} [∀ i, Fintype (Labels J i)]
    (hζ : ∀ u, data.S u ≠ 0 → HasDerivAt data.ζ (-data.X u) u)
    {g₃ : L}
    (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
    (lg : (markedShort g₂ g₃).Point → ℂ)
    (law : ∀ a, proj (lg a) = markedMapPoint (algebraMap L ℂ) g₂ g₃ a)
    (M : ∀ i, J i → (markedShort g₂ g₃).Point)
    (affine : ∀ z, data.S z ≠ 0 → ∃ h, proj z = .some (data.X z) (data.Y z/2) h)
    (zeros : ∀ z, data.S z = 0 ↔ proj z = 0)
    (nx : ∀ i j, markedX (M i j) ≠ 0) (ny : ∀ i j, markedY (M i j) ≠ 0)
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

open Q484.HeightGrid
include data affine zeros in
theorem rankStopSectionGeneratedLog
    (u : A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange L).baseChange ℂ).Point)
    (hproj : proj = (markedTransport (markedComplexCurve (F:=L) g₂ g₃)).toAddMonoidHom.comp
      (u.toAddMonoidHom.comp data.projC))
    (F : Type) [Field F] [CharZero F] [Algebra L F] [Algebra F ℂ] [IsScalarTower L F ℂ] :
    let move := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let ρ := u.trans ((markedTransport (markedComplexCurve (F:=L) g₂ g₃)).trans move.symm)
    let exp := ρ.toAddMonoidHom.comp data.projC
    let emb := complexPointEmbedding (markedShort g₂ g₃) F
    let log := fun x => Function.invFun exp (emb x)
    let B := ((markedShort g₂ g₃).baseChange F).Point
    (∀ x, exp (log x) = emb x) ∧
    (∃ D : SigmaExtension B F, ∀ x y z, algebraMap F ℂ ((D.μ x y z).toMul : F) =
      sigmaMultiply data.S (log x) (log y) (log z)) ∧
    ∀ (l : B → ℂ) (D : SigmaExtension B F), (∀ x, move.symm (proj (l x)) = emb x) →
      (∀ x y z, algebraMap F ℂ ((D.μ x y z).toMul : F) = sigmaMultiply data.S (l x) (l y) (l z)) →
      ∀ x y z, algebraMap F ℂ ((D.μ x y z).toMul : F) = sigmaMultiply data.S (log x) (log y) (log z) := by
  intro move ρ exp emb log B
  have law' (x) : exp (log x) = emb x :=
    Function.invFun_eq ((show Function.Surjective exp from ρ.surjective.comp data.onto) (emb x))
  have law'' (x) : move.symm (proj (log x)) = emb x := by
    rw [hproj]
    exact law' x
  have ex (z) := (zeros z).symm.trans ((data.hz z).trans (data.exactness z))
  have build := markedArchUniData g₂ g₃ data.disc proj affine zeros data.h ex data.ode F
  obtain ⟨d⟩ := build log law''
  refine ⟨law',markedArchSigmaExists d,?_⟩
  intro l D hl hr
  obtain ⟨d'⟩ := build l hl
  exact markedArchSigmaTransfer D d' d hr
#print axioms rankStopSectionGeneratedLog
end Q484.HeightFull.MarkedArchClassical
