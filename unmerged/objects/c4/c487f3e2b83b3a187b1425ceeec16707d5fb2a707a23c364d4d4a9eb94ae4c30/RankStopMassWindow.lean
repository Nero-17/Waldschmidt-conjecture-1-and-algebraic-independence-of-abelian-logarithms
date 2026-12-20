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

open Q484.JointCrystal
private theorem cast_move {U V W : WeierstrassCurve.Affine ℂ}
    (e : U = V) (f : U = W) (g : V = W) (x : W.Point) :
    bettiPointCast e ((markedTransport f).symm x) = (markedTransport g).symm x := by
  subst V W
  rfl

include data in
theorem rankStopMassWindow
    (u : A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange L).baseChange ℂ).Point)
    (hproj : proj = (markedTransport (markedComplexCurve (F:=L) g₂ g₃)).toAddMonoidHom.comp
      (u.toAddMonoidHom.comp data.projC))
    (hX : data.X = FW.wp data.periods)
    (dlmf : DlmfZetaPrime) (compact : FW.RainerCompact data.periods)
    (free : ∀ i, LinearIndependent ℤ (M i))
    (K : Type) [Field K] [CharZero K] [Algebra L K] [Algebra K ℂ] [IsScalarTower L K ℂ]
    (F : Type) [Field F] [CharZero F] [Algebra L F] [Algebra F ℂ] [IsScalarTower L F ℂ]
    [Algebra F K] [IsScalarTower L F K] [IsScalarTower F K ℂ] :
    let D := data.markedLogChart hζ proj lg law M affine zeros nx ny
    let ρ := u.trans ((markedTransport (markedComplexCurve (F:=L) g₂ g₃)).trans
      (markedTransport (markedComplexCurve (F:=F) g₂ g₃)).symm)
    ∃ C : ∀ i, WindowChart D data.periods data.Λ data.quasi i (markedShort g₂ g₃) F,
      (∀ i x, (C i).u x = ρ (data.projC x)) ∧
      (∀ i j, algebraMap L ℂ (marks (fun i j => markedY (M i j)) i j) = D.Y (D.q i j)) := by
  intro D ρ
  have surj : Function.Surjective proj := by
    rw [hproj]
    exact (markedTransport (markedComplexCurve (F:=L) g₂ g₃)).surjective.comp
      (u.surjective.comp data.onto)
  obtain ⟨hs,hY,_⟩ := data.markedLogChart_spec hζ proj lg law M affine zeros nx ny free
  refine ⟨fun i => (data.windowChart D rfl rfl hX rfl rfl dlmf compact i (hs i) proj affine zeros surj K).descend F, ?_, hY⟩
  intro i x
  change bettiPointCast (bettiComplexEq (markedShort g₂ g₃) F K)
    ((markedTransport (markedComplexCurve (F:=K) g₂ g₃)).symm (proj x)) = _
  rw [cast_move _ _ (markedComplexCurve (F:=F) g₂ g₃),hproj]
  rfl
#print axioms rankStopMassWindow
end Q484.HeightFull.MarkedArchClassical
