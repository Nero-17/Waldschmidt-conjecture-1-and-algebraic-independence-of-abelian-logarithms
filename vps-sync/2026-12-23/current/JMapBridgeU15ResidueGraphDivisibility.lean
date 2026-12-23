import Q484.Crystal.ClearedVanish
import Q484.Crystal.PlaneVanish
import Q484.CrystalFull.LiftGraph

namespace Q484.CrystalFull
open Filter MvPolynomial Q484.Crystal

/-- U15comm 的特殊纤维好点相容步骤调用 u15ResidueGraphDivisibility。
以原 D、T、b 的余有限图表示消去 rep，输入好点的非零及分母条件即可取图上目标。
局部弦律与目标等于 b x 的识别留给主卡。整除仅在 k 上成立。 -/
theorem u15ResidueGraphDivisibility {k : Type*} [Field k] [DecidableEq k]
    [IsAlgClosed k] [Infinite k] (D : WeierstrassCurve k) [D.IsElliptic]
    (T : Bool × Bool → MvPolynomial Bool k) (b : AddMonoid.End D.toAffine.Point)
    (rep : represents D T b) :
    let P := fun j => T (false,j)
    let Q := fun j => T (true,j)
    planeEquation D ∣ planeCleared D (P false) (Q false) (P true) (Q true) ∧
    ∀ x : D.toAffine.Point, x ≠ 0 →
      (∀ i, eval (affineCoords D.toAffine x) (Q i) ≠ 0) →
      ∃ y, onGraph D.toAffine P Q x y := by
  intro P Q
  have div : planeEquation D ∣ planeCleared D (P false) (Q false) (P true) (Q true) := by
    apply plane_dvd_cofinite D
    unfold represents at rep
    filter_upwards [rep] with x hx
    exact planeCleared_of_onGraph D P Q hx
  refine ⟨div, ?_⟩
  intro x hx hq
  letI : (D.map (RingHom.id k)).toAffine.IsElliptic := by
    rw [WeierstrassCurve.map_id]
    infer_instance
  have partialMap := specialized_partial_map (RingHom.id k) D P Q div
  simp only [WeierstrassCurve.map_id, MvPolynomial.map_id] at partialMap
  obtain ⟨U, _, f, hf⟩ := partialMap (fun i => ⟨x, hx, hq i⟩)
  exact ⟨f x, hx, hq, (hf x).2 ((hf x).1.mpr ⟨hx, hq⟩)⟩

#print axioms u15ResidueGraphDivisibility
end Q484.CrystalFull
