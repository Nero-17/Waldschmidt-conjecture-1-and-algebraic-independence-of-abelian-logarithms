import Q484.JointCrystal.PairRealActionN7
import Q484.JointCrystal.PairRealSpectrumN7

namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut
open Q484.Quant Q484.Crystal Q484.CrystalFull Q484.MovingCompare WeierstrassCurve.Affine
open Q484.General Q484.Upper Q484.Stopping
open scoped Classical
attribute [local instance] weierstrassAction
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem pairRealPointEquiv23 {S L Ω₀ : Type} [Fintype S] [DecidableEq S]
    [Field L] [NumberField L] [Field Ω₀] [Algebra L Ω₀] [DecidableEq Ω₀]
    [Algebra Ω₀ ℂ] [IsGalois L Ω₀] (F : IntermediateField L Ω₀) [IsGalois L F]
    [NumberField F] [DecidableEq F] {d N : ℕ} [NeZero N]
    {W : Option S → WeierstrassCurve.Affine L}
    (h : Fin d ≃ Q484.CrystalFull.Letter S)
    (betti : ∀ i, CurveBetti (W i) Ω₀)
    (ρ : (F ≃ₐ[L] F) →* CoordinateAut (Q484.CrystalFull.Letter S) N)
    (hρ : ∀ g : Ω₀ ≃ₐ[L] Ω₀, ρ (g.restrictNormal F) = manyNodeLetterAct betti N (NeZero.ne N) g)
    (pts : (Fin d → ZMod N) → ManyNodePoints W F N)
    (coords : ∀ y i j, Point.map (W' := W i) (IsScalarTower.toAlgHom L F Ω₀) (pts y i j).val =
      (manyNodeDecode betti N (y ∘ h.symm) i j).val) :
    let π := fun g => (curveBoxTransport (manyNodeBoxMatrix N h (ρ g)).val
      (manyNodeBoxMatrix N h (ρ g)).isUnit).toEquiv
    ∀ g y i j, pts (π g y) i j = torsionTranslate N g (pts y i j) := by
  have decode : ∀ (g : Ω₀ ≃ₐ[L] Ω₀) x i t, manyNodeDecode betti N (ρ (g.restrictNormal F) x) i t =
      torsionTranslate N g (manyNodeDecode betti N x i t) := by
    intro g x i t
    rw [hρ, manyNodeDecode_act]
  obtain ⟨pts',coords',hp⟩ := manyPairPoints betti N F ρ decode h
  have same : pts' = pts := by
    funext y i j
    apply Subtype.ext
    apply Point.map_injective (W' := W i) (IsScalarTower.toAlgHom L F Ω₀)
    exact (coords' y i j).trans (coords y i j).symm
  subst pts'
  exact hp

#print axioms pairRealPointEquiv23
end Q484.JointCrystal
