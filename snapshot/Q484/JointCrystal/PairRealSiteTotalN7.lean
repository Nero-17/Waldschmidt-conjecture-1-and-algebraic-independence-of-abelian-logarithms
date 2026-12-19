import Q484.JointCrystal.PairRealTotalBadN7
import Q484.JointCrystal.PairRealEdgeN7
import Q484.Scales.TensorScale

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.FourierCut Q484.Smooth Q484.Scales
open WeierstrassCurve.Affine Finset
open scoped Classical
set_option maxHeartbeats 2000000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} (h : Fin d ≃ Letter ι)
    (N : ℕ) [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem pairRealSiteTotalN7 {K F : Type} [Field K] [Field F] [Algebra K F]
    [DecidableEq F] [Algebra F ℂ] {E : Option ι → WeierstrassCurve.Affine K}
    (betti : ∀ i, CurveBetti (E i) F)
    (M : IntermediateField K F) [DecidableEq M] (P : (Fin d → ZMod N) → ManyNodePoints E M N)
    (hp : ∀ y i j, Point.map (W' := E i) (IsScalarTower.toAlgHom K M F) (P y i j).val =
      (manyNodeDecode betti N (y ∘ h.symm) i j).val)
    {level p D W : ℕ} {δ η : ℝ}
    (pole : Fin p → Set (Fin d → ℝ)) (hd : 0 < d)
    (hx : 2 ≤ gridY level)
    (hs : Fintype.card (Option ι × Fin 2) * ⌊gridY level⌋₊ ^ 40 ≤ N ^ 2)
    (hδ : 0 < δ) (hwidth : (δ + 3 * η) * N ≤ D)
    (hw : D * W ^ 40 ≤ N) (hscale : (2 * d + p) * ⌊gridY level⌋₊ ^ 40 ≤ W ^ 40)
    (ht : ∀ j, (siteTube N η (pole j)).card * W ^ 40 ≤ Fintype.card (Fin d → Fin N)) :
    ∃ bad : ℕ, bad * ⌈gridY level⌉₊ ^ 8 ≤ Fintype.card G ∧
      ∀ (A : Matrix (Fin d) (Fin d) (ZMod N)) (hA : IsUnit A),
      let grid := fun y : G => torsionEquiv d N (curveBoxTransport A hA y.toAdd)
      ∃ badSet : Finset G, badSet.card ≤ bad ∧
        (∀ y ∉ badSet, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (grid y))
          (siteDomain δ pole)ᶜ) ∧ ∀ y ∉ badSet, manyPairValid P y.toAdd := by
  have hc := pairRealSiteEdgeN7 pole hd hδ hwidth hw hscale ht
  have hb := pairRealTotalBadN7 h N betti M P hp (siteDomain δ pole) η
    (gridY level) hx hs hc
  refine ⟨_, hb, ?_⟩
  intro A hA
  exact pairRealBadN7 A hA (manyPairValid P) (siteDomain δ pole) η _ le_rfl

#print axioms pairRealSiteTotalN7
end Q484.JointCrystal
