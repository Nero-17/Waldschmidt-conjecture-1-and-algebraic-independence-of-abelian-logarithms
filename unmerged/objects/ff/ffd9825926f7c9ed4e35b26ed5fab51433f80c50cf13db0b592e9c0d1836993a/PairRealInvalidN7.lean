import Q484.JointCrystal.PairRealBadN7
import Q484.JointCrystal.ManyPairLocalMask
import Q484.JointCrystal.CurveBoxBad

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.FourierCut Q484.Smooth
open WeierstrassCurve.Affine Finset
open scoped Classical
set_option maxHeartbeats 2000000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} (h : Fin d ≃ Letter ι)
    (N : ℕ) [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem pairRealInvalidN7 {K F : Type} [Field K] [Field F] [Algebra K F]
    [DecidableEq F] [Algebra F ℂ] {E : Option ι → WeierstrassCurve.Affine K}
    (betti : ∀ i, CurveBetti (E i) F)
    (M : IntermediateField K F) [DecidableEq M] (P : (Fin d → ZMod N) → ManyNodePoints E M N)
    (hp : ∀ y i j, Point.map (W' := E i) (IsScalarTower.toAlgHom K M F) (P y i j).val =
      (manyNodeDecode betti N (y ∘ h.symm) i j).val)
    (T : Matrix (Fin d) (Fin d) (ZMod N)) (hT : IsUnit T)
    (Ω : Set (Fin d → ℝ)) (η x : ℝ) (hx : 2 ≤ x)
    (hs : Fintype.card (Option ι × Fin 2) * ⌊x⌋₊ ^ 40 ≤ N ^ 2)
    (hc : (univ.filter (fun z : Fin d → Fin N =>
        Metric.infDist (Q484.FourierCut.gridPoint z) Ωᶜ < 3 * η)).card * ⌊x⌋₊ ^ 40 ≤
        Fintype.card (Fin d → ZMod N)) :
    let grid := fun y : G => torsionEquiv d N (curveBoxTransport T hT y.toAdd)
    ∃ badSet : Finset G, badSet.card * ⌈x⌉₊ ^ 8 ≤ Fintype.card G ∧
      (∀ y ∉ badSet, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (grid y)) Ωᶜ) ∧
      ∀ y ∉ badSet, manyPairValid P y.toAdd := by
  intro grid
  let invalid := univ.filter (fun y : Fin d → ZMod N => ¬ manyPairValid P y)
  let cut := univ.filter (fun z : Fin d → Fin N =>
    Metric.infDist (Q484.FourierCut.gridPoint z) Ωᶜ < 3 * η)
  have hi : invalid = manyPairChartSet h N := by
    ext y
    simp only [invalid, mem_filter, mem_univ, true_and, manyPairValidChart h N betti M P hp y,
      not_not]
  have hb : invalid.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod N) := by
    rw [hi]
    have ht := manyPairChartBound h N
    rw [Nat.card_eq_fintype_card] at ht
    apply Nat.le_of_mul_le_mul_right _ (show 0 < N ^ 2 from pow_pos (NeZero.pos N) _)
    calc
      _ = ((manyPairChartSet h N).card * N ^ 2) * ⌊x⌋₊ ^ 40 := by ac_rfl
      _ ≤ (Fintype.card (Option ι × Fin 2) * Fintype.card (Fin d → ZMod N)) *
          ⌊x⌋₊ ^ 40 := Nat.mul_le_mul_right _ ht
      _ = Fintype.card (Fin d → ZMod N) * (Fintype.card (Option ι × Fin 2) *
          ⌊x⌋₊ ^ 40) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hs
  obtain ⟨badSet,hle,hpoint,hkeep⟩ :=
    pairRealBadN7 T hT (manyPairValid P) Ω η (invalid.card + cut.card) (le_refl _)
  refine ⟨badSet,?_,hpoint,hkeep⟩
  rw [Fintype.card_congr (Multiplicative.toAdd : G ≃ (Fin d → ZMod N))]
  apply globalShift_bad_budget hx
  refine (Nat.mul_le_mul_right _ hle).trans ?_
  rw [Nat.add_mul, two_mul]
  exact Nat.add_le_add hb hc

#print axioms pairRealInvalidN7
end Q484.JointCrystal

