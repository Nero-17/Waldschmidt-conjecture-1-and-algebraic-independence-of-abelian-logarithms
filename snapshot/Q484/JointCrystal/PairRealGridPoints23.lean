import Q484.JointCrystal.PairRealPointEquiv23
import Q484.JointCrystal.PairRealGridJet23

namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut
open Q484.Quant Q484.Crystal Q484.CrystalFull Q484.MovingCompare WeierstrassCurve.Affine
open Q484.General Q484.Upper Q484.Stopping Q484.HeightGrid Q484.Geometry
open Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart
open scoped Classical
attribute [local instance] weierstrassAction
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem pairRealGridPoints23 {S K L : Type} [Fintype S] [DecidableEq S]
    [Field K] [NumberField K] [Field L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] [IsGalois K L] (F : IntermediateField K L) [IsGalois K F]
    [NumberField F] [DecidableEq F] {d N : ℕ} [NeZero N]
    (k₂ g₃ : Option S → K)
    (h : Fin d ≃ Q484.CrystalFull.Letter S)
    (D : ∀ i, CurveBetti ((fun a : Option S => markedShort (k₂ a) (g₃ a)) i) L)
    (ρ : (F ≃ₐ[K] F) →* CoordinateAut (Q484.CrystalFull.Letter S) N)
    (hρ : ∀ g : L ≃ₐ[K] L, ρ (g.restrictNormal F) = manyNodeLetterAct D N (NeZero.ne N) g) :
    let π := fun g => (curveBoxTransport (manyNodeBoxMatrix N h (ρ g)).val
      (manyNodeBoxMatrix N h (ρ g)).isUnit).toEquiv
    ∃ pts : (Fin d → ZMod N) → ManyNodePoints (fun a : Option S => markedShort (k₂ a) (g₃ a)) F N,
      (∀ y i j, Point.map (W' := markedShort (k₂ i) (g₃ i)) (IsScalarTower.toAlgHom K F L)
        (pts y i j).val = (manyNodeDecode D N (y ∘ h.symm) i j).val) ∧
      ∀ g y i j, pts (π g y) i j = torsionTranslate N g (pts y i j) := by
  have decode : ∀ (g : L ≃ₐ[K] L) x i t, manyNodeDecode D N (ρ (g.restrictNormal F) x) i t =
      torsionTranslate N g (manyNodeDecode D N x i t) := by
    intro g x i t
    rw [hρ, manyNodeDecode_act]
  exact manyPairPoints D N F ρ decode h

#print axioms pairRealGridPoints23
end Q484.JointCrystal
