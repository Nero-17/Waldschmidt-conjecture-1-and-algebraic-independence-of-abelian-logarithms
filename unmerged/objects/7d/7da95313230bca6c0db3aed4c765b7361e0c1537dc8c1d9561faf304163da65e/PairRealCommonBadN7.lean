import Q484.JointCrystal.PairRealInvalidTransportN7
import Q484.JointCrystal.PairRealEdgeN7

namespace Q484.JointCrystal
open Q484.Height Q484.Height.SigmaPeriods Q484.Height.MarkedProjection Q484.Quant Q484.FourierCut
open scoped Classical
attribute [local instance] weierstrassAction

theorem pairRealCommonBadN7 {ι K M : Type} [Field K] [Field M] [Algebra K M]
    [DecidableEq M] {E : Option ι → WeierstrassCurve.Affine K} {N d : ℕ} [NeZero N]
    (P : (Fin d → ZMod N) → ManyNodePoints E M N)
    (π : (M ≃ₐ[K] M) → Equiv.Perm (Fin d → ZMod N))
    (hp : ∀ g y i j, P (π g y) i j = torsionTranslate N g (P y i j))
    (Ω : Set (Fin d → ℝ)) (η x : ℝ) (hx : 2 ≤ x)
    (geom : Finset (Fin d → ZMod N))
    (hg : geom.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod N))
    (hi : (Finset.univ.filter (fun y => ¬ manyPairValid P y)).card * ⌊x⌋₊ ^ 40 ≤
      Fintype.card (Fin d → ZMod N))
    (hd : ∀ y ∉ geom, 3 * η ≤ Metric.infDist
      (Q484.FourierCut.gridPoint (torsionEquiv d N y)) Ωᶜ) :
    let skipped := (Finset.univ.filter (fun y => ¬ manyPairValid P y)) ∪ geom
    ∀ g, (curveBoxBad skipped (π g)).card * ⌈x⌉₊ ^ 8 ≤
      Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
      ∀ y ∉ curveBoxBad skipped (π g), manyPairValid P y.toAdd ∧
        3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint
          (torsionEquiv d N (π g y.toAdd))) Ωᶜ := by
  intro skipped g
  refine ⟨curveBoxBad_budget skipped (π g) hx ?_, ?_⟩
  · unfold skipped
    refine (Nat.mul_le_mul_right _ (Finset.card_union_le _ _)).trans ?_
    rw [Nat.add_mul, two_mul]
    exact Nat.add_le_add hi hg
  · intro y hy
    rw [curveBoxBad_iff] at hy
    have hv := (pairRealInvalidTransportN7 P π hp g).1 y.toAdd
    refine ⟨hv.mp ?_, hd _ (fun h => hy (Finset.mem_union.mpr (Or.inr h)))⟩
    by_contra h
    exact hy (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))

#print axioms pairRealCommonBadN7
end Q484.JointCrystal

