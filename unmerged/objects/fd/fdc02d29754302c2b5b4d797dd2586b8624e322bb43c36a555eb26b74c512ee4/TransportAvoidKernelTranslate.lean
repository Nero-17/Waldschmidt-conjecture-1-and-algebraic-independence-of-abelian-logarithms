import Q484.Crystal.TraceTwoAuto
import Q484.Crystal.TraceSlopeCoordinate
import Q484.CrystalFull.LiftFunctionField

namespace Q484.Crystal
open Q484.CrystalFull Filter WeierstrassCurve.Affine
variable {k : Type*} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
    (E : WeierstrassCurve k) [E.IsElliptic]

theorem transport_vertical_distinct :
    ∀ᶠ R in (cofinite : Filter E.toAffine.Point), R ≠ 0 ∧
      affineCoords E.toAffine R true ≠ affineCoords E.toAffine (-R) true ∧ R + R ≠ 0 := by
  filter_upwards [trace_no_two_torsion E.toAffine 0] with R h
  cases R with
  | zero => exact (h.1 rfl).elim
  | some x y g =>
    have ne : y ≠ E.toAffine.negY x y := by
      intro e
      apply h.2.2
      change 2*y + E.a₁*x + E.a₃ = 0
      unfold WeierstrassCurve.Affine.negY at e
      linear_combination e
    refine ⟨h.1,ne,?_⟩
    rw [Point.add_some (fun t => ne t.2)]
    exact Point.some_ne_zero _

theorem transport_vertical_translate (T : Bool × Bool → MvPolynomial Bool k)
    (β : AddMonoid.End E.toAffine.Point) (gb : represents E T β)
    (P : E.toAffine.Point) (hp : P ≠ 0) :
    ∃ Q : E.toAffine.Point, Q ≠ 0 ∧
      affineCoords E.toAffine P false ≠ affineCoords E.toAffine Q false ∧
      onGraph E.toAffine (fun j => T (false,j)) (fun j => T (true,j)) (P+Q) (β (P+Q)) ∧
      β Q ≠ 0 ∧
      (β P ≠ 0 → affineCoords E.toAffine (β (P+Q)) false ≠ affineCoords E.toAffine (-β Q) false) ∧
      (β P = 0 → affineCoords E.toAffine (β (P+Q)) true ≠ affineCoords E.toAffine (-β Q) true) := by
  letI := infinite_affine_points E.toAffine
  letI := finite_kernel_of_graph gb
  obtain ⟨H,hH⟩ := trace_two_surjective_auto E.toAffine (β P)
  change (2 : ℕ) • H = β P at hH
  rw [two_nsmul] at hH
  have shift (Z : E.toAffine.Point) : Tendsto (fun R => Z+R) cofinite cofinite :=
    (show Function.Injective (fun R => Z+R) from fun _ _ e => add_left_cancel e).tendsto_cofinite
  have u := trace_kernel_cofinite β
  obtain ⟨Q,hq,hg,hb,ht⟩ := ((avoid_vertical_abscissa E.toAffine (affineCoords E.toAffine P false)).and
    (((shift P).eventually gb).and ((u.eventually (transport_vertical_distinct E)).and
      (((shift H).comp u).eventually (transport_vertical_distinct E))))).exists
  refine ⟨Q,hq.1,Ne.symm hq.2,hg,hb.1,?_,?_⟩
  · intro hn
    apply Ne.symm
    apply trace_slope_coordinate _ _ _ (neg_ne_zero.mpr hb.1) hg.2.2.1
    · intro e
      rw [map_add] at e
      apply ht.2.2
      change H + β Q + (H + β Q) = 0
      rw [add_add_add_comm,hH,← add_assoc,e]
      exact neg_add_cancel _
    · rw [neg_neg,map_add]
      exact fun e => hn (add_right_cancel (e.trans (zero_add _).symm))
  · intro h
    rw [map_add,h,zero_add]
    exact hb.2.1

#print axioms transport_vertical_translate
end Q484.Crystal
